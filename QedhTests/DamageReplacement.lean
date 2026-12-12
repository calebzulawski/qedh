import QedhTests.XMage.Snapshot

namespace Qedh.Tests.DamageReplacement
open Cards

set_option maxRecDepth 6500

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot,generation⟩
private def card (face : Face Text) (place : Place) (owner := Player.one)
    (counters : List CounterKind := []) : Card Text := {printed := face,place,owner,counters}
private def passes : List Move := [.act .one .pass,.act .two .pass]
private def source (s : State Text) (slot : Nat) (target : Target) (amount : Nat) : DamageEvent Text :=
  ⟨r slot,s.board.lookup (r slot),target,amount,false⟩
private def reserve (amount : Nat) (recipient : Target) : ActiveDamageRule :=
  {origin := r 10, controller := .one, rule := ⟨.preventUpTo amount,{}⟩,
    duration := .untilEndOfTurn, recipient := some recipient}

private def competingShields : State Text :=
  let recipient := Target.object (r 1)
  let damage := AbilityBody.withTarget .anyDamageTarget fun who =>
    [.sequence (.damageTarget who 2) (.changeLife .controller 1)]
  let spell : Face Text := {name := "Damage", types := [.instant], abilities := [.text (.spell damage)]}
  {cards := [card spell (.stack .one [recipient]),card grizzlyBears (.battlefield .two) .two [.shield]],
   damageRules := [reserve 2 recipient]}

private def shieldChoice := replay book competingShields passes

#guard shieldChoice.any fun s => (XMage.roundTripState s).toOption == some s

/-- CR 616.1 and 122.1c. The affected controller can spend either shield.
The rest of the spell waits until that damage event has been processed. -/
theorem order_changes_which_shield_survives : (do
    let waiting ← shieldChoice
    let useCounter := DamageSelection.mk (.shieldCounter (r 1)) none
    let usePool := DamageSelection.mk (.created 0) none
    guard (waiting.life.one == 20 &&
      (waiting.board.lookup (r 0)).any (·.zone == .stack) &&
      (play? book waiting (.act .one .pass)).isNone &&
      (play? book waiting (.chooseDamageReplacement .one useCounter)).isNone)
    let counter ← play? book waiting (.chooseDamageReplacement .two useCounter)
    let pool ← play? book waiting (.chooseDamageReplacement .two usePool)
    return counter.countersAt? (.object (r 1)) == some [] &&
      counter.damageRules == competingShields.damageRules && pool.countersAt? (.object (r 1)) == some [.shield] &&
      pool.damageRules.isEmpty && counter.damageChoice.isNone && pool.damageChoice.isNone &&
      counter.priorityHolder? book == some .one && pool.priorityHolder? book == some .one &&
      counter.life.one == 21 && pool.life.one == 21 &&
      (pool.board.lookup (r 0 1)).any (·.zone == .graveyard .one)) = some true := by decide +kernel

/-- CR 615.7 and 616.1. Each player allocates their shield to identified
sources in APNAP order. Damage and lifelink wait for both allocations. -/
theorem divided_shields_use_apnap : (do
    let lifelink := {grizzlyBears with abilities := [.keyword .lifelink]}
    let initial : State Text := {
      cards := [card lifelink (.battlefield .one),card grizzlyBears (.battlefield .one),
        card lifelink (.battlefield .two) .two,card grizzlyBears (.battlefield .two) .two],
      damageRules := [reserve 3 (.player .two),reserve 3 (.player .one)]}
    let hit := source initial
    let waiting := dealDamage book initial [hit 0 (.player .two) 4,hit 1 (.player .two) 3,
      hit 2 (.player .one) 4,hit 3 (.player .one) 3]
    let first := DamageSelection.mk (.created 1) none
    let second := DamageSelection.mk (.created 0) none
    guard ((play? book waiting (.chooseDamageReplacement .two second [(0,3)])).isNone &&
      (play? book waiting (.chooseDamageReplacement .one first [(2,1),(2,2)])).isNone &&
      (play? book waiting (.chooseDamageReplacement .one first [(2,2),(0,1)])).isNone &&
      (play? book waiting (.chooseDamageReplacement .one first [(2,2)])).isNone)
    let handled ← play? book waiting (.chooseDamageReplacement .one first [(2,1),(3,2)])
    guard (handled.life == .both 20 && handled.turnActivity.damageReceived == .both 0 &&
      handled.resolutionOffer? book == some ⟨some .two,.chooseDamageReplacement [
        ⟨second,[(0,(hit 0 (.player .two) 4).receipt),(1,(hit 1 (.player .two) 3).receipt)],some 3⟩]⟩)
    let result ← play? book handled (.chooseDamageReplacement .two second [(0,2),(1,1)])
    return result.life == ⟨18,19⟩ && result.turnActivity.damageReceived == .both 4 &&
      result.damageRules.isEmpty && (result.resolutionOffer? book).isNone) = some true := by decide +kernel

/-- CR 615.7 and 615.12. An unpreventable packet leaves a finite shield
intact. A later packet spends only the points it actually prevents. -/
theorem prevention_pool_survives_unpreventable_damage :
    let unpreventable : DamageRule := ⟨.cannotPrevent,{dealer := .thisObject}⟩
    let face := {grizzlyBears with abilities := [.text (.staticRules {damageRules := [unpreventable]})]}
    let pool := reserve 3 (.player .two)
    let initial : State Text := {cards := [card face (.battlefield .one),
      card grizzlyBears (.battlefield .one)],damageRules := [pool]}
    let first := dealDamage book initial [source initial 0 (.player .two) 2,source initial 1 (.player .two) 1]
    let later := dealDamage book first [source first 1 (.player .two) 3]
    first.life.two = 18 ∧ first.damageRules = [{pool with rule.kind := .preventUpTo 2}] ∧
      later.life.two = 17 ∧ later.damageRules = [] ∧ (finishCleanup first book).damageRules = [] := by decide +kernel

/-- CR 615.10. A static amount prevents that many points from each
matching source even when several sources deal damage simultaneously. -/
theorem fixed_prevention_applies_per_source :
    let ward := Ability.text (.staticRules {damageRules := [⟨.preventFixed 1,{recipient := .player .controller}⟩]})
    let initial : State Text := {cards := [card {grizzlyBears with abilities := [ward]} (.battlefield .one),
      card grizzlyBears (.battlefield .two) .two,card grizzlyBears (.battlefield .two) .two]}
    let result := dealDamage book initial [source initial 1 (.player .one) 3,source initial 2 (.player .one) 3]
    result.life.one = 16 ∧ result.damageChoice = none := by decide +kernel

/-- CR 614.5 and 616.1f. Damage amplification and prevention can produce
different totals. When more than one remains, the same chooser answers again. -/
theorem repeat_replacement_selection : (do
    let clauses : StaticRules := {
      damageRules := [⟨.increase 2,{}⟩,⟨.preventFixed 2,{}⟩],
      damageMultipliers := [⟨.any,2,.any⟩]}
    let initial : State Text := {cards := [card {grizzlyBears with abilities := [.text (.staticRules clauses)]} (.battlefield .one)]}
    let waiting := dealDamage book initial [source initial 0 (.player .two) 2]
    let increment := DamageSelection.mk (.staticRule ⟨r 0,0,0⟩) (some 0)
    let prevent := DamageSelection.mk (.staticRule ⟨r 0,0,1⟩) (some 0)
    let double := DamageSelection.mk (.multiplier ⟨r 0,0,0⟩) (some 0)
    let ended ← play? book waiting (.chooseDamageReplacement .two prevent)
    let increased ← play? book waiting (.chooseDamageReplacement .two increment)
    guard (increased.life.two == 20 && (play? book increased (.chooseDamageReplacement .two increment)).isNone)
    let dealt ← play? book increased (.chooseDamageReplacement .two double)
    return ended.life.two == 20 && ended.damageChoice.isNone &&
      dealt.life.two == 14 && dealt.damageChoice.isNone) = some true := by decide +kernel

/-- CR 122.1c. One shield counter covers both simultaneous sources of
damage to the same permanent. A second shield remains available. -/
theorem simultaneous_damage_uses_one_counter :
    let initial : State Text := {cards := [card grizzlyBears (.battlefield .one) .one [.shield,.shield],
      card grizzlyBears (.battlefield .two) .two,card grizzlyBears (.battlefield .two) .two]}
    let result := dealDamage book initial [source initial 1 (.object (r 0)) 3,source initial 2 (.object (r 0)) 4]
    result.countersAt? (.object (r 0)) = some [.shield] ∧ (result.cards[0]?).any (·.damage == 0) := by decide +kernel

/-- Whole-damage prevention covers all matching sources for the protected
permanent in that event. Choosing it first leaves the shield counter intact. -/
theorem whole_prevention_covers_recipient : (do
    let ward := Ability.text (.staticRules {damageRules := [⟨.prevent,{recipient := .permanent .thisObject}⟩]})
    let face := {grizzlyBears with abilities := [ward]}
    let initial : State Text := {cards := [card face (.battlefield .one) .one [.shield],
      card grizzlyBears (.battlefield .two) .two,card grizzlyBears (.battlefield .two) .two]}
    let waiting := dealDamage book initial [source initial 1 (.object (r 0)) 3,source initial 2 (.object (r 0)) 4]
    let ward := DamageSelection.mk (.staticRule ⟨r 0,0,0⟩) (some 0)
    let result ← play? book waiting (.chooseDamageReplacement .one ward)
    return result.damageChoice.isNone && result.countersAt? (.object (r 0)) == some [.shield] &&
      (result.cards[0]?).any (·.damage == 0)) = some true := by decide +kernel

/-- CR 615.11. An instruction creates a separate shield for each
creature present at resolution. Spending one leaves the other intact. -/
theorem separate_shield_for_each_creature : (do
    let cover : Face Text := {name := "Cover", types := [.instant], abilities := [.text (.spell {
      instructions := [.createDamageShield (.several (.permanents (.permanents (.hasType .creature)))) 2 .untilEndOfTurn]})]}
    let initial : State Text := {cards := [card cover (.stack .one []),card grizzlyBears (.battlefield .one),
      card grizzlyBears (.battlefield .two) .two]}
    let shielded ← replay book initial passes
    let first := dealDamage book shielded [source shielded 2 (.object (r 1)) 3]
    let second := dealDamage book first [source first 1 (.object (r 2)) 1]
    return (first.cards[1]?).any (·.damage == 1) && (second.cards[2]?).any (·.damage == 0) &&
      second.damageRules.length == 1 && second.damageRules.head?.any (·.rule.kind == .preventUpTo 1)) =
    some true := by decide +kernel

end Qedh.Tests.DamageReplacement
