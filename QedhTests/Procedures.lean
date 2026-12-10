import Qedh.Play
import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Procedures

open Cards

private def spell (text : List (Instruction [])) : Card Text := {
  printed := {name := "Test spell", types := [.sorcery], abilities := [.text (.spell {instructions := text})]}
  owner := .one
  place := .stack .one }

private def secondChoice : Instruction [] :=
  .chooseBetween (.specified .two) (.changeLife .controller 4) (.changeLife .controller (-2))

private def firstChoice : Instruction [] :=
  .chooseBetween .controller secondChoice (.changeLife .controller 7)

private def opened := replay book ({cards := [spell [firstChoice, .changeLife .controller 1]]} : State Text)
  [.act .one .pass, .act .two .pass]

/-- Both players use the same answer type. The first branch can itself suspend,
and the saved last instruction must run exactly once on every path. -/
theorem nested_choices_resume_once : (do
    let s ← opened
    guard (Play.decision s book == .confirm .one [true, false])
    guard ((play? book s (.confirm .two true)).isNone &&
      (play? book s (.answer none (.confirm true))).isNone &&
      (play? book s (.chooseMana .one [])).isNone)
    let .instructions prompt := s.procedure | none
    let .instructionChoice (.yesNo menu) := prompt.question | none
    let some (.instructions [next]) := menu.select? true | none
    guard (decide (next.op = .chooseBetween (.specified .two) (.changeLife .controller 4) (.changeLife .controller (-2))))
    let later ← play? book s (.confirm .one true)
    guard (later.life.one == 20 && Play.decision later book == .confirm .two [true, false] &&
      (play? book later (.confirm .one false)).isNone)
    let yes ← play? book later (.confirm .two true)
    let no ← play? book later (.confirm .two false)
    let declined ← play? book s (.confirm .one false)
    return (yes.life.one, no.life.one, declined.life.one, yes.resolutionPrompt.isNone,
      (play? book yes (.confirm .two true)).isNone)) = some (25, 19, 28, true, true) := by decide +kernel

/-- In a supplied position, the pending draw owns the next input even if the
stored window says priority and a player has zero life. -/
theorem pending_draw_owns_input : (Id.run do
    let s : State Text := {
      cards := [], life := ⟨0,20⟩, window := .priority .one
      drawChoice := some ⟨.two, .reveal ⟨0,0⟩, []⟩}
    let healthy := {s with life := .both 20}
    let untap := {healthy with window := .turnAction, step := .untap}
    return Play.decision s book == .revealDraw .two && !(pending s book).isEmpty &&
      (s.priorityCheckpoint? book).isNone && (play? book s (.stateBased [])).isNone &&
      (play? book healthy (.act .one .pass)).isNone && (play? book untap .finishUntap).isNone) = true := by decide +kernel

/-- An offered reference identifies one incarnation. An answer using a stale
reference or a replacement incarnation cannot select the saved branch. -/
theorem selection_checks_incarnation : (Id.run do
    let old : Ref := ⟨0,0⟩
    let now : Ref := ⟨0,1⟩
    let choice := InstructionChoice.object ⟨[(old, .instructions [])]⟩
    let initial : State Text := {cards := [spell []]}
    let changed : State Text := {cards := [{spell [] with generation := 1}]}
    return choice.bind? initial (.selectObject old) == some (.instructions []) &&
      (choice.bind? changed (.selectObject old)).isNone &&
      (choice.bind? changed (.selectObject now)).isNone) = true := by decide +kernel

/-- Saving a suspended nested choice preserves both its data and the result of
answering it. Older replays can also supply a shuffle directly as referee. -/
private def snapshotChecks : Option Bool := do
  let s ← opened
  let pending ← play? book s (.confirm .one true)
  let loaded ← (XMage.roundTripState pending).toOption
  let move := Move.confirm .two false
  let restored ← (Lean.fromJson? (α := Move) (Lean.toJson move)).toOption
  let shuffle := Lean.Json.mkObj [("shuffleOutcome", Lean.Json.mkObj [("order", Lean.Json.arr #[])])]
  let legacy ← (Lean.fromJson? (α := Move) shuffle).toOption
  return decide (loaded = pending) && restored == move && legacy == .shuffleOutcome [] && Lean.toJson legacy == shuffle &&
    play? book loaded restored == play? book pending move

#guard snapshotChecks == some true

end Qedh.Tests.Procedures
