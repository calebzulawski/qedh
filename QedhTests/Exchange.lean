import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Exchange
open Cards

private def r (n : Nat) : Ref := ⟨n, 0⟩
private def onStack (ops : List (Instruction [])) : Card Text :=
  {printed := {name := "Exchange", types := [.instant], abilities := [.text (.spell {instructions := ops})]},
   owner := .one, place := .stack .one}
private def creature (pt : Stats) (owner : Player := .one) : Card Text :=
  {printed := {grizzlyBears with stats := some pt}, owner, place := .battlefield owner}

private def resolve (s : State Text) := replay book s [.act .one .pass, .act .two .pass]

private def totals : Instruction [] := .exchangeLife (.specified .one) (.specified .two)
private def mixed : Instruction [] :=
  .exchange (.values (.life (.specified .two)) (.stat (.specific (r 1)) .toughness))

/-- CR 701.12c. A trigger for the gain sees the opponent's completed loss, even
though the gain is listed first. Doubling the gain changes only its own amount. -/
theorem simultaneous_life : (do
    let condition := RuleCondition.atLeast (.constant 3) (.lifeTotal (.specified .two))
    let observer := {grizzlyBears with abilities := [
      .text (.staticRules {lifeGainMultipliers := [(.controller, 2)]}),
      .text (.triggered (.gainsLife .controller) {} (some condition))]}
    let s : State Text := {cards := [onStack [totals],
      {printed := observer, owner := .one, place := .battlefield .one}], life := ⟨3,10⟩}
    let origin ← s.stack.head?
    let done := totals.apply book s origin ⟨[],rfl⟩ none
    return done.life == ⟨17,3⟩ && done.waiting.map AbilityInstance.origin ==
      [.trigger (.gainsLife .controller) (.gainedLife .one 14 (r 0)) (some condition)]) =
    some true := by decide

/-- CR 701.12g and 613.4b. Measure current toughness including both counters.
Set the base to the old life total, then the counters still apply on top. -/
theorem mixed_sets_base : (do
    let s : State Text := {cards := [onStack [mixed],
      {creature ⟨0,13⟩ with counters := [.plusOne,.plusOne]}], life := ⟨20,7⟩}
    let done ← resolve s
    let obj ← done.board.lookup (r 1)
    let [effect] := done.effects | none
    return done.life.two == 15 && obj.stat? .toughness .base == some 7 &&
      obj.creatureStats == some ⟨2,9⟩ && effect.layer == .ptSet && effect.change == .setStat .toughness 7 &&
      effect.duration == .indefinite) = some true := by decide

/-- Both assignments to one creature occupy the same layer-7b effect. Later
counters still modify the assigned characteristics in their original axes. -/
theorem both_stats_on_one_creature : (do
    let target := ObjectOperand.specific (slots := []) (r 1)
    let op := Instruction.exchange (.values (.stat target .power) (.stat target .toughness))
    let s : State Text := {cards := [onStack [op], creature ⟨2,5⟩]}
    let done ← resolve s
    let [e] := done.effects | none
    let changed := done.edit (r 1) fun card => {card with counters := [.plusOne]}
    let obj ← changed.board.lookup (r 1)
    return e.layer == .ptSet && e.change == .setStat .power 5 && e.additional == [.setStat .toughness 2] &&
      obj.creatureStats == some ⟨6,3⟩) = some true := by decide

/-- Prohibiting the life change prevents even the characteristic-setting effect. -/
theorem refused_gain : (do
    let patient := creature ⟨0,13⟩
    let s : State Text := {cards := [onStack [mixed], {patient with printed := {patient.printed with
      abilities := [.text (.staticRules {lifeRestrictions := [(.opponents,.gain)]})]}}], life := ⟨20,7⟩}
    let origin ← s.stack.head?
    return mixed.apply book s origin ⟨[],rfl⟩ none == s) = some true := by decide

/-- A new incarnation of the same physical card cannot finish the old exchange. -/
theorem reincarnation : (do
    let s : State Text := {cards := [onStack [mixed], {creature ⟨0,13⟩ with generation := 1}], life := ⟨20,7⟩}
    let origin ← s.stack.head?
    return mixed.apply book s origin ⟨[],rfl⟩ none == s) = some true := by decide

/-- Control moves in one layer update, preserves ownership, and lasts past cleanup. -/
theorem control_exchange : (do
    let op : Instruction [] := .exchange (.control (.specific (r 1)) (.specific (r 2)))
    let s : State Text := {cards := [onStack [op], creature ⟨2,2⟩, creature ⟨1,1⟩ .two]}
    let done ← resolve s
    let [a,b] := done.effects | none
    let first ← done.cleanupChanges.board.lookup (r 1)
    let second ← done.cleanupChanges.board.lookup (r 2)
    return a.timestamp == b.timestamp && a.resolvedFrom == b.resolvedFrom &&
      first.values.controller == some .two && first.card.owner == .one &&
      second.values.controller == some .one && second.card.owner == .two) = some true := by decide

#guard (do
  let s : State Text := {cards := [onStack [mixed, totals], creature ⟨0,13⟩]}
  let loaded ← (XMage.roundTripState s).toOption
  return loaded == s && resolve loaded == resolve s) == some true

#guard (Lean.fromJson? (α := Instruction []) (Lean.Json.mkObj [("exchangeLife", Lean.Json.mkObj [
  ("left", Lean.toJson (SinglePlayer.specified (slots := []) .one)),
  ("right", Lean.toJson (SinglePlayer.specified (slots := []) .two))])])).toOption == some totals

end Qedh.Tests.Exchange
