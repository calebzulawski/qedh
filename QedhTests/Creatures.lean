import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Creatures
open Cards

private def ref (i : Nat) := Ref.mk i 0
private def permanent (f : Face Text) (p := Player.one) : Card Text :=
  {printed := f, place := .battlefield p,owner := p,controlledSinceTurnBegan := some p}
private def steal := AbilityBody.withTarget (.permanent (.hasType .creature)) fun t => [.untilEndOfTurn (.target t) .gainControl]
private def stealer (p : Player) := permanent {forest with abilities := [.text (.activated {} steal)]} p
private def bear : Face Text := {grizzlyBears with abilities := [.text (.activated {tapSource := true} {}),.text (.activated {untapSource := true} {})]}

/-- Two ordinary resolving activations take and return a creature in the same main phase. Regaining it starts a new tenure. -/
theorem continuous_control : (do
    let s : State Text := {cards := [permanent bear,stealer .one,stealer .two,permanent grizzlyBears .two]}
    let target := ref 0
    let stealWith := fun i => Action.activate (ref i) 0 [.object target]
    guard (canAttack s.board .one target && isLegal book s .one (.activate target 0 []))
    let theirs ← replay book s [.act .one .pass,.act .two (stealWith 2),.act .two .pass,.act .one .pass]
    let o ← theirs.board.lookup target
    guard (o.values.controller == some .two && o.card.controlledSinceTurnBegan.isNone && !canTapSource .two o)
    let back ← replay book theirs [.act .one (stealWith 1),.act .one .pass,.act .two .pass]
    let tapped := back.edit target (fun c => {c with tapped := true})
    guard (!canAttack back.board .one target && !isLegal book back .one (.activate target 0 []) && !isLegal book tapped .one (.activate target 1 []))
    let blocking := {back with active := .two,attackers := [ref 3]}
    guard (canBlock blocking blocking.board ⟨target,ref 3⟩)
    let next := beginTurn back .one 3 book
    return (canAttack next.board .one target,canTapSource .one (← next.board.lookup target))) = some (true,true) := by decide +kernel

/-- Creature typing, including haste, is evaluated when taking the action. A noncreature can build up control tenure. -/
theorem animation_and_haste :
    let old := permanent forest
    let fresh := {old with controlledSinceTurnBegan := none}
    let f : Effect Text := {layer := .typeLine,selector := .ref (ref 0),timestamp := 1,change := .typeLine [.addTypes [.creature]]}
    let hasten : Effect Text := {layer := .ability,selector := .ref (ref 0),timestamp := 2,change := .grantKeyword .haste}
    let s : State Text := {cards := [old],effects := [f]}
    canAttack s.board .one (ref 0) ∧ !canAttack {s with cards := [fresh]}.board .one (ref 0) ∧
      canAttack {s with cards := [fresh],effects := [f,hasten]}.board .one (ref 0) := by decide

end Qedh.Tests.Creatures
