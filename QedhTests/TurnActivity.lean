import QedhTests.XMage.Snapshot
import Qedh.Rules.CR702Bloodthirst

namespace Qedh.Tests.TurnActivity
open Cards

set_option maxRecDepth 6000

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot,generation⟩
private def card (face : Face Text) (place : Place) (owner := Player.one) : Card Text :=
  {printed := face,place,owner}
private def passes : List Move := [.act .one .pass,.act .two .pass]
private def goblin := Subtype.classified .creature "Goblin"
private def elf := Subtype.classified .creature "Elf"
private def red := Mana.colored .red
private def price : ResourcePrice := {mana.exact := [red]}

private def hit (s : State Text) (source : Nat) (target : Target) (amount : Nat) (combat := false) : DamageEvent Text :=
  ⟨r source,s.board.lookup (r source),target,amount,combat⟩

/-- CR 700.10. A paid activation records both its source and a mana ability
used to pay for it. The fact survives loss of abilities, expires next turn,
and cannot follow a card through a zone change. -/
theorem activation_source_history : (do
    let activator := {grizzlyBears with abilities :=
      [.text (.activated {mana := {toCost := {generic := 1}}} {})]}
    let initial : State Text :=
      {cards := [card activator (.battlefield .one), card forest (.battlefield .one)]}
    let action := Action.activate (r 0) 0 []
    guard ((play? book initial (.act .one action)).isNone && !initial.wasActivatedThisTurn (r 0))
    let green := Mana.colored .green
    let paid ← play? book initial (.act .one action {taps := [(r 1, green)], spent := [green]})
    let stripped := paid.edit (r 0) fun c => {c with printed.abilities := []}
    let source ← stripped.board.lookup (r 0)
    let test := RuleCondition.wasActivatedThisTurn (slots := []) .source
    let holds := fun (s : State Text) => test.holds s (.spell source) ⟨[],rfl⟩ book
    let exiled := stripped.moveToTop (r 0) .exile
    let nextTurn := enterUntap stripped .two 2
    return holds stripped && paid.wasActivatedThisTurn (r 1) &&
      !holds exiled && !exiled.wasActivatedThisTurn (r 0 1) && !holds nextTurn) = some true := by decide

#guard (do
  let s : State Text := ({cards := [card forest (.battlefield .one)]} : State Text).recordActivation (r 0)
  let loaded ← (XMage.roundTripState s).toOption
  let saved := Lean.toJson s
  let activity ← (saved.getObjVal? "turnActivity" >>= Lean.Json.getObj?).toOption
  let legacy ← (Lean.fromJson? (α := State Text)
    (saved.setObjVal! "turnActivity" (.obj (activity.erase "activationSources")))).toOption
  return loaded == s && legacy == {s with turnActivity := {}}) == some true

/-- CR 702.54a–c. Both bloodthirst occurrences count actual damage dealt,
including damage that produced poison. Prevented damage contributes nothing. -/
theorem bloodthirst_counts_damage : (do
    let vampire := {grizzlyBears with abilities :=
      [Ability.bloodthirst (.fixedIfDamaged 2),Ability.bloodthirst .damageReceived]}
    let infect := {grizzlyBears with abilities := [.keyword .infect]}
    let prevent := {grizzlyBears with abilities := [.text (.staticRules {damageRules :=
      [⟨.prevent,{dealer := .thisObject}⟩]})]}
    let start : State Text := {
      cards := [card vampire (.stack .one),card infect (.battlefield .one),
        card grizzlyBears (.battlefield .two) .two,card prevent (.battlefield .one)]}
    let damaged := dealDamage book start
      [hit start 1 (.player .two) 3,hit start 1 (.player .two) 1,
       hit start 2 (.player .one) 5,hit start 3 (.player .two) 6]
    let entered ← replay book damaged passes
    let withoutDamage ← replay book start passes
    let tokens := createTokenFaces book entered [.one,.two] vampire 1
    return damaged.turnActivity.damageReceived == ⟨5,4⟩ && damaged.turnActivity.lifeLost == ⟨5,0⟩ &&
      entered.countersAt? (.object (r 0 1)) == some (List.replicate 6 .plusOne) &&
      withoutDamage.countersAt? (.object (r 0 1)) == some [] &&
      tokens.countersAt? (.object (r 4)) == some (List.replicate 6 .plusOne) &&
      tokens.countersAt? (.object (r 5)) == some (List.replicate 7 .plusOne)) = some true := by decide +kernel

/-- CR 702.137a. A payment by the opponent enables spectacle even if they
regain the life. Infect and a loss by the caster do not enable it. -/
theorem spectacle_uses_life_lost : (do
    let spell := {grizzlyBears with cost := some {generic := 4}, abilities := [Ability.spectacle price]}
    let infect := {grizzlyBears with abilities := [.keyword .infect]}
    let start : State Text := {cards := [card spell .hand,card infect (.battlefield .one)],mana := ⟨[red],[]⟩}
    let method := CastMethod.usingAlternative (.stack 0) (.spectacle price)
    let announce := fun s => Play.prepareCast? book s .one (r 0) (method := method)
    let poisoned := dealDamage book start [hit start 1 (.player .two) 2]
    let ownPayment ← payLife? book poisoned .one 2
    guard ((announce start).isNone && (announce ownPayment).isNone)
    let opposingPayment ← payLife? book ownPayment .two 1
    let regained := changeLifeOn book opposingPayment.board opposingPayment (r 1) .two 1
    let move ← announce regained
    let cast ← play? book regained move
    let done ← replay book cast passes
    return regained.life .two == 20 && regained.turnActivity.damageReceived .two == 2 &&
      regained.turnActivity.lifeLost .two == 1 &&
      (done.cards[0]?).any (fun c => c.place == .battlefield .one &&
        c.stackAlternative? == some (.spectacle price) && c.manaSpentToCast == [red]) &&
      (enterUntap regained .two (regained.turn + 1)).turnActivity == {}) = some true := by decide +kernel

/-- CR 119.5, 119.7 and 702.137a. Blocked life loss leaves no history.
An actual loss in a simultaneous life exchange remains recorded. -/
theorem life_history_records_actual_deltas : (do
    let protection := {grizzlyBears with abilities := [.text (.staticRules {lifeRestrictions := [(.controller,.lose)]})]}
    let state : State Text := {cards := [card protection (.battlefield .two) .two], life := ⟨15,20⟩}
    let dealt := dealDamage book state [hit state 0 (.player .two) 4]
    let blocked := exchangeLife book dealt (r 0) .one .two
    let gone := exileTogether book blocked [r 0]
    let exchanged := exchangeLife book gone (r 0) .one .two
    return blocked.life == ⟨15,20⟩ && blocked.turnActivity.lifeLost == .both 0 &&
      blocked.turnActivity.damageReceived == ⟨0,4⟩ &&
      exchanged.life == ⟨20,15⟩ && exchanged.turnActivity.lifeLost == ⟨0,5⟩) = some true := by decide +kernel

/-- CR 702.76a. Prowl consults combat damage to a player. A source that
subsequently changes type and leaves still qualifies through its old type. -/
theorem prowl_reads_combat_source_at_time : (do
    let spell : Face Text := {
      name := "Kindred spell", types := [.kindred,.sorcery], subtypes := [goblin], cost := some {generic := 5},
      abilities := [Ability.prowl price]}
    let attacker := {grizzlyBears with subtypes := [goblin]}
    let state : State Text := {
      cards := [card spell .hand,card attacker (.battlefield .one) .two,
        card attacker (.battlefield .two) .one,card grizzlyBears (.battlefield .two)],mana := ⟨[red],[]⟩}
    let method := CastMethod.usingAlternative (.stack 0) (.prowl price)
    let announce := fun s => Play.prepareCast? book s .one (r 0) (method := method)
    let wrong := dealDamage book state [hit state 1 (.player .two) 1,
      hit state 1 (.object (r 3)) 1 true,hit state 2 (.player .one) 1 true]
    guard ((announce wrong).isNone && wrong.turnActivity.combatDamageTypes == ⟨[],[goblin]⟩)
    let dealt := dealDamage book wrong [hit wrong 1 (.player .two) 1 true]
    let changed := dealt.edit (r 1) fun c => {c with printed.subtypes := [elf]}
    let gone := exileTogether book changed [r 1]
    let move ← announce gone
    let cast ← play? book gone move
    return gone.turnActivity.combatDamageTypes == ⟨[goblin],[goblin]⟩ &&
      (cast.cards[0]?).any (fun c => c.stackAlternative? == some (.prowl price) && c.manaSpentToCast == [red])) =
    some true := by decide +kernel

/-- CR 702.117a. An opponent's spell and a copy on the stack cannot
substitute for an earlier cast by the player who announces surge. -/
theorem surge_requires_own_cast : (do
    let early : Face Text := {name := "Early spell", types := [.instant], cost := some {}, abilities := [.text (.spell {})]}
    let surge := {early with cost := some {generic := 9}, abilities := [Ability.surge price,.text (.spell {})]}
    let start : State Text := {
      mana := ⟨[red],[]⟩, spellsCastThisTurn := ⟨0,1⟩,
      cards := [card surge .hand,card early .hand,card early (.stack .two) .two]}
    let method := CastMethod.usingAlternative (.stack 0) (.surge price)
    let announce := fun s => Play.prepareCast? book s .one (r 0) (method := method)
    let copy ← copyStackSpell? book start (r 2) .one
    guard ((announce start).isNone && (announce copy).isNone)
    let earlier ← play? book copy (.act .one (.cast (r 1) []))
    let move ← announce earlier
    let paid ← play? book earlier move
    return paid.spellsCastThisTurn == ⟨2,1⟩ &&
      (paid.cards[0]?).any (fun c => c.stackAlternative? == some (.surge price) && c.manaSpentToCast == [red])) =
    some true := by decide +kernel

/-- CR 608.2g and 118.9a–b. An instructed cast can use a qualifying
alternative unless the instruction already names an alternative price. -/
theorem instructed_cast_uses_available_alternative : (do
    let spell := {grizzlyBears with cost := some {generic := 5}, abilities := [Ability.spectacle price]}
    let offer := fun cost => (Ability.text (.spell {instructions :=
      [.offerCardPlay .controller (.specific (r 1)) (.cast .front) cost]}) : Ability Text)
    let start := fun cost => ({mana := ⟨[red],[]⟩,cards := [
      card {name := "Offer",types := [.instant],abilities := [offer cost]} (.stack .one),
      card spell .exile]} : State Text)
    let option := (CastAbilityLocation.stack 0, StackCastAlternative.spectacle price)
    let move := Move.castOfferedCard .one (some []) {spent := [red]} (alternative := some option)
    let unqualified ← replay book (start .printed) passes
    let qualified ← payLife? book (start .printed) .two 1
    let prompt ← replay book qualified passes
    let forced ← payLife? book (start .withoutManaCost) .two 1
    let free ← replay book forced passes
    guard (unqualified.offeredStackAlternatives book .one == [] && (play? book unqualified move).isNone &&
      prompt.offeredStackAlternatives book .one == [option] && free.offeredStackAlternatives book .one == [] &&
      (play? book free move).isNone)
    let cast ← play? book prompt move
    return (cast.cards[1]?).any (fun c => c.place.zone c.owner == .stack &&
      c.stackAlternative? == some (.spectacle price) && c.manaSpentToCast == [red])) = some true := by decide +kernel

end Qedh.Tests.TurnActivity
