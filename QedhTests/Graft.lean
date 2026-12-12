import QedhTests.XMage.Snapshot
import Qedh.Rules.CR702Graft

namespace Qedh.Tests.Graft
open Cards

set_option maxRecDepth 6500

private def r (slot : Nat) : Ref := ⟨slot,0⟩
private def passes : List Move := [.act .one .pass,.act .two .pass]

/-- CR 702.58a–b. Each instance supplies entry counters and its own
optional transfer when a different creature enters. -/
theorem two_instances : (do
    let face : Face Text := {
      name := "Graft creature"
      types := [.creature]
      stats := some ⟨0,0⟩
      abilities := Ability.graft 1 ++ Ability.graft 2}
    let initial : State Text := {mana := ⟨[.colored .green,.colorless],[]⟩,cards := [
      {printed := face,owner := .one,place := .stack .one},
      {printed := grizzlyBears,owner := .one,place := .hand}]}
    let entered ← replay book initial passes
    guard ((entered.board.lookup (r 0).next).any (·.card.counters == [.plusOne,.plusOne,.plusOne]) &&
      entered.waiting.isEmpty)
    let cast := Move.act .one (.cast (r 1) []) {spent := [.colored .green,.colorless]}
    let queued ← replay book entered (cast :: passes)
    let [first,second] := queued.waiting | none
    let firstChoice ← replay book queued (.stackTriggers .one [.plain first.id,.plain second.id] :: passes)
    let secondChoice ← replay book firstChoice (.confirm .one true :: passes)
    let done ← play? book secondChoice (.confirm .one true)
    return (done.board.lookup (r 0).next).any (·.card.counters == [.plusOne]) &&
      (done.board.lookup (r 1).next.next).any (·.card.counters == [.plusOne,.plusOne])) =
    some true := by decide +kernel

theorem rechecks_source_counters : (do
    let face := {grizzlyBears with abilities := Ability.graft 1}
    let before : State Text := {cards := [
      {printed := face,owner := .one,place := .battlefield .one,counters := [.plusOne]},
      {printed := grizzlyBears,owner := .two,place := .battlefield .two}]}
    let queued := recordEvent book before (.enteredBattlefield (r 1))
    let enteredWithoutCounters := recordEvent book (before.edit (r 0) fun c => {c with counters := []})
      (.enteredBattlefield (r 1))
    let [trigger] := queued.waiting | none
    let stacked ← play? book queued (.stackTriggers .one [.plain trigger.id])
    let removed := changeCounterBatch book stacked.board stacked [⟨.object (r 0),.plusOne,-1,some .two,true⟩]
    let done ← replay book removed passes
    return enteredWithoutCounters.waiting.isEmpty && done.resolutionPrompt.isNone &&
      (done.board.lookup (r 1)).any (·.card.counters.isEmpty)) = some true := by decide +kernel

theorem impossible_transfer_skips_choice : (do
    let face := {grizzlyBears with abilities := Ability.graft 1}
    let immune := {grizzlyBears with abilities := [.text (.staticRules {
      counterRules := [⟨.thisObject,none,false,.forbidPlacement⟩]})]}
    let before : State Text := {cards := [
      {printed := face,owner := .one,place := .battlefield .one,counters := [.plusOne]},
      {printed := immune,owner := .two,place := .battlefield .two}]}
    let queued := recordEvent book before (.enteredBattlefield (r 1))
    let [trigger] := queued.waiting | none
    let stacked ← play? book queued (.stackTriggers .one [.plain trigger.id])
    let prevented ← replay book stacked passes
    let departed ← replay book (exileTogether book stacked [r 1]) passes
    return prevented.resolutionPrompt.isNone && departed.resolutionPrompt.isNone &&
      (prevented.board.lookup (r 0)).any (·.card.counters == [.plusOne]) &&
      (departed.board.lookup (r 0)).any (·.card.counters == [.plusOne])) = some true := by decide +kernel

end Qedh.Tests.Graft
