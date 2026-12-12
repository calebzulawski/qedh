import QedhTests.XMage.Snapshot

namespace Qedh.Tests.DamageRedirection
open Cards

set_option maxRecDepth 6500

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot,generation⟩
private def card (printed : Face Text) (owner := Player.one) (counters : List CounterKind := []) : Card Text :=
  {printed, owner, place := .battlefield owner, counters}
private def hit (s : State Text) (slot : Nat) (target : Target) (amount : Nat) (combat := false) : DamageEvent Text :=
  ⟨r slot,s.board.lookup (r slot),target,amount,combat⟩
private def redirect (controller : Player) (recipient : DamageRecipientMatch) (target : Target)
    (remaining : Option Nat := none) : ActiveDamageRule :=
  {origin := r 12, controller, duration := .untilEndOfTurn, rule := ⟨.redirect (.fixed target) remaining,{recipient}⟩}

private def newRecipient := Target.object (r 1)
private def moveToProtectedCreature : State Text :=
  let dealer := {grizzlyBears with abilities := [.keyword .lifelink]}
  let protection : Ability Text := .text (.staticRules {damageRules := [
    ⟨.preventFixed 2,{recipient := .permanent .thisObject}⟩]})
  let creature := {grizzlyBears with abilities := [protection]}
  let initial : State Text := {
    cards := [card dealer,card creature .one [.shield]],
    damageRules := [redirect .two (.player .controller) newRecipient (some 2)]}
  dealDamage book initial [hit initial 0 (.player .two) 3]

#guard (XMage.roundTripState moveToProtectedCreature).toOption == some moveToProtectedCreature

/-- CR 614.9, 616.1 and 616.2. The new recipient's controller orders
newly applicable rules. The original source still accounts for lifelink. -/
theorem redirects_recheck_recipient : (do
    let waiting := moveToProtectedCreature
    let protection := DamageSelection.mk (.staticRule ⟨r 1,0,0⟩) (some 1)
    let shield := DamageSelection.mk (.shieldCounter (r 1)) none
    guard (waiting.life == .both 20 &&
      (play? book waiting (.chooseDamageReplacement .two shield)).isNone)
    let next ← play? book waiting (.chooseDamageReplacement .one protection)
    return next.life == ⟨21,19⟩ && next.damageChoice.isNone && next.damageRules.isEmpty &&
      next.countersAt? (.object (r 1)) == some [.shield] && (next.cards[1]?).any (·.damage == 0)) =
    some true := by decide +kernel

/-- CR 614.5 and 614.9. Returning a redirected portion cannot apply the
first rule again. Final damage from the same source triggers toxic once. -/
theorem chained_redirect_keeps_used_occurrences :
    let dealer := {grizzlyBears with abilities := [.keyword (.toxic 2)]}
    let initial : State Text := {
      cards := [card dealer],
      damageRules := [redirect .two (.player .controller) (.player .one) (some 1),
        redirect .one (.player .controller) (.player .two)]}
    let next := dealDamage book initial [hit initial 0 (.player .two) 3 true]
    next.damageChoice = none ∧ next.life = ⟨20,17⟩ ∧
      (next.playerCounters .two).count .poison = 2 ∧ next.damageRules = initial.damageRules.drop 1 :=
  by decide +kernel

/-- CR 614.9. When a bound recipient leaves the battlefield or ceases
to be damageable, the original damage is dealt and the quota is untouched. -/
theorem missing_or_ineligible_destination :
    let target := Target.object (r 1)
    let rule := redirect .two (.player .controller) target (some 2)
    let initial : State Text := {cards := [card grizzlyBears,card grizzlyBears],damageRules := [rule]}
    let gone := initial.moveToTop (r 1) .exile
    let artifact := {grizzlyBears with types := [.artifact]}
    let changed := initial.edit (r 1) (fun c => {c with printed := artifact})
    let check := fun s =>
      let result := dealDamage book s [hit s 0 (.player .two) 3]
      result.life == ⟨20,17⟩ && result.damageRules == [rule] && result.damageChoice.isNone
    check gone && check changed := by decide +kernel

/-- CR 614.9 and 616.1. A single redirection quota can be divided across
simultaneous damage to the chooser and a creature they control. -/
theorem shared_redirect_quota : (do
    let recipients := DamageRecipientMatch.either (.player .controller) (.permanent (.matching .any .controller))
    let initial : State Text := {
      cards := [card grizzlyBears,card grizzlyBears .two]
      damageRules := [redirect .two recipients (.player .one) (some 2)]}
    let waiting := dealDamage book initial [hit initial 0 (.player .two) 2,hit initial 0 (.object (r 1)) 2]
    let split := DamageSelection.mk (.created 0) none
    guard ((play? book waiting (.chooseDamageReplacement .two split [(0,1)])).isNone &&
      (play? book waiting (.chooseDamageReplacement .one split [(0,1),(1,1)])).isNone)
    let next ← play? book waiting (.chooseDamageReplacement .two split [(0,1),(1,1)])
    return next.life == ⟨18,19⟩ && (next.cards[1]?).any (·.damage == 1) &&
      next.damageRules.isEmpty) = some true := by decide +kernel

/-- CR 615.5 and 614.16. Prevention's resulting counters are placed by
an effect even when the original damage was a turn-based action. -/
theorem prevention_counter_follow_up_is_an_effect :
    let defend := Ability.text (.staticRules {damageRules := [
      ⟨.preventWith (.putCounters .plusOne),{recipient := .permanent .thisObject}⟩]})
    let doubler := Ability.text (.staticRules {counterRules := [
      ⟨.thisObject,some .plusOne,true,.multiplyPlacement 2⟩]})
    let initial : State Text := {cards := [card {grizzlyBears with abilities := [defend,doubler]},card grizzlyBears .two]}
    let result := dealDamage book initial [hit initial 1 (.object (r 0)) 3 true]
    result.countersAt? (.object (r 0)) = some (List.replicate 6 .plusOne) ∧
      (result.cards[0]?).any (·.damage == 0) := by decide +kernel

/-- CR 615.13. Whole prevention produces one occurrence for its
simultaneous packets. A triggered amount counts the damage it prevented. -/
theorem prevention_trigger_records_only_prevented_damage : (do
    let protection : Ability Text := .text (.staticRules {damageRules := [
      ⟨.prevent,{recipient := .permanent .thisObject}⟩]})
    let listen : Ability Text := .text (.triggered (.damagePrevented {recipient := .permanent .thisObject} true)
      {instructions := [.adjustLife .controller .gain .eventAmount]})
    let creature := {grizzlyBears with abilities := [protection,listen]}
    let unblockable : Ability Text := .text (.staticRules {damageRules := [⟨.cannotPrevent,{dealer := .thisObject}⟩]})
    let initial : State Text := {cards := [card creature,card grizzlyBears .two,card grizzlyBears .two,
      card {grizzlyBears with abilities := [unblockable]} .two]}
    let target := Target.object (r 0)
    let first := hit initial 1 target 2
    let second := hit initial 2 target 3
    let dealt := dealDamage book initial [first,second,hit initial 3 target 1]
    let [ability] := dealt.waiting | none
    let .trigger _ (.damagePrevented record) _ := ability.origin | none
    guard (record == ⟨r 0,[first.receipt,second.receipt]⟩ && (dealt.cards[0]?).any (·.damage == 1))
    let stacked ← play? book dealt (.stackTriggers .one [.plain ability.id])
    let done ← replay book stacked [.act .one .pass,.act .two .pass]
    return done.life.one == 25) = some true := by decide +kernel

/-- CR 615.5, 615.12 and 120.4. An unconditional action still occurs
after unpreventable damage. Only actual prevention supplies "that much". -/
theorem unpreventable_damage_still_runs_unconditional_follow_up :
    let victim := DamageRecipientMatch.player .controller
    let action : Ability Text := .text (.staticRules {damageRules := [
      ⟨.preventWith (.gainLife (.fixed 2)),{recipient := victim}⟩,
      ⟨.preventWith (.gainLife .prevented),{recipient := victim}⟩]})
    let forbid : Ability Text := .text (.staticRules {damageRules := [⟨.cannotPrevent,{dealer := .thisObject}⟩]})
    let initial : State Text := {cards := [card {grizzlyBears with abilities := [action]},
      card {grizzlyBears with abilities := [forbid]} .two]}
    let waiting := dealDamage book initial [hit initial 1 (.player .one) 4]
    let fixed := DamageSelection.mk (.staticRule ⟨r 0,0,0⟩) (some 0)
    (play? book waiting (.chooseDamageReplacement .one fixed)).any fun next =>
      next.life == ⟨18,20⟩ && next.turnActivity.lifeLost.one == 4 && next.damageChoice.isNone :=
  by decide +kernel

end Qedh.Tests.DamageRedirection
