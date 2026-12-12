import Qedh.Play
import Qedh.Cards

namespace Qedh.Tests.Expend
open Cards

private def r (slot : Nat) : Ref := ⟨slot,0⟩

/-- Two mana crosses two thresholds even if the spell's locked price is
three. The order matters when the observer is itself a sacrifice cost. -/
theorem actual_mana_at_payment : (do
    let observer : Face Text := {
      name := "Watcher", types := [.enchantment],
      abilities := [2,3,4,5].map fun n => .text (.triggered (.expends .controller n) {})}
    let face : Face Text := {
      name := "Spell", types := [.instant], cost := some {generic := 3},
      abilities := [.keyword .convoke, .text (.staticRules {costRules := [
        {onlySelf := true, change := .additionalZone .sacrifice (.hasType .enchantment)}]})]}
    let s : State Text := {
      cards := [{printed := face, owner := .one, place := .hand},
        {printed := observer, owner := .one, place := .battlefield .one},
        {printed := grizzlyBears, owner := .one, place := .battlefield .one}]
      mana := ⟨[.colorless,.colorless], []⟩
      manaSpentCastingThisTurn := ⟨2,7⟩}
    let choices : AnnouncementChoices := {zonePayments := [(0,r 1)]}
    let action := Action.cast (r 0) [] .ordinary choices
    let payment : Payment := {spent := [.colorless,.colorless], substitutions := [.convoke (r 2)]}
    let earlier ← play? book s (.act .one action payment)
    let later ← play? book s (.act .one action {payment with spellOrder := [.zone 0,.mana]})
    let event := GameEvent.castingManaSpent .one (r 0).next 2 payment.spent
    return earlier.waiting.map AbilityInstance.origin ==
      [.trigger (.expends .controller 3) event, .trigger (.expends .controller 4) event] &&
      later.waiting.isEmpty && earlier.manaSpentCastingThisTurn == ⟨4,7⟩ &&
      later.manaSpentCastingThisTurn == ⟨4,7⟩) = some true := by decide +kernel

/-- A paid activation spends from the pool without contributing to expend.
The next turn resets both players' totals. -/
theorem activation_and_turn_boundary : (do
    let activator : Face Text := {
      name := "Activator", types := [.artifact],
      abilities := [.text (.activated {mana.generic := 1} {})]}
    let s : State Text := {
      cards := [{printed := activator, owner := .one, place := .battlefield .one}]
      mana := ⟨[.colorless],[]⟩, manaSpentCastingThisTurn := ⟨3,7⟩}
    let next ← play? book s (.act .one (.activate (r 0) 0 []) {spent := [.colorless]})
    return next.mana.one.isEmpty && next.manaSpentCastingThisTurn == ⟨3,7⟩ &&
      (enterUntap next .two (next.turn + 1)).manaSpentCastingThisTurn == .both 0) =
    some true := by decide +kernel

end Qedh.Tests.Expend
