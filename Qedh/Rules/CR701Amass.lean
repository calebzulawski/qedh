import Qedh.Rules.CR111Tokens
import Qedh.Rules.CR608PermanentActions
import Qedh.Rules.CR611Continuous

namespace Qedh

private def armySubtype : Subtype := .classified .creature "Army"

/-- CR 701.47a. The selected permanent must currently be an Army creature
controlled by the amassing player, including Armies with changeling. -/
def Board.armies (board : Board α) (player : Player) : List Ref :=
  (board.filter fun object => object.zone == .battlefield && object.values.controller == some player &&
    object.values.face.types.contains .creature && object.values.face.subtypes.contains armySubtype).map Object.ref

def AmassAction.token (action : AmassAction) : TokenSpec :=
  {subtypes := [action.subtype, armySubtype].eraseDups, colors := [.black], stats := some ⟨0,0⟩}

/-- CR 701.47a–c. Place counters before adding the creature subtype. The
completion event and result name the chosen incarnation even if the counter
placement was prevented. A player can also finish with no Army to choose. -/
def completeAmass [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (action : AmassAction) (choice : Option Ref) : State α × Option Ref := Id.run do
  let army := choice.filter (s.board.armies action.player).contains
  let mut next := s
  if let some r := army then
    next := placePermanentActionCounters book s r action.player action.amount
    if (next.board.lookup r).any (fun o => !o.values.face.subtypes.contains action.subtype) then
      next := applyContinuous next origin [r] [(.typeLine,.typeLine [.addSubtypes [action.subtype]])] .indefinite
  return (recordEvent book next (.amassed ⟨action,army⟩), army)

/-- Choose from the actual board after the token creation event and all of
its replacement and entry choices. This choice uses the ordinary live menu. -/
def chooseAmassedArmy [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (action : AmassAction) (after : ChoiceBody .objectResult) : State α × Option Ref :=
  match s.board.armies action.player with
  | [] => completeAmass book s origin action none
  | [only] => completeAmass book s origin action (some only)
  | available =>
    let menu := available.map fun army =>
      let branch : BoundInstruction := ⟨after.slots, .finishAmass action army after.op, after.outer, after.sticker⟩
      (army, ChoiceContinuation.instructions [branch])
    ({s with resolutionPrompt := some ⟨action.player,.instructionChoice (.object ⟨menu⟩),origin,[]⟩}, none)

/-- CR 701.47a. Create one 0/0 Army only when there is no controlled Army
creature. Counter placement and the selection follow the creation itself. -/
def beginAmass [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (action : AmassAction) (after : ChoiceBody .objectResult) : State α × Option Ref := Id.run do
  if action.subtype.family? != some .creature then return (s, none)
  let started := if (s.board.armies action.player).isEmpty then
    createTokens book s [action.player] action.token 1 (some origin) else s
  if let some prompt := started.resolutionPrompt then
    let choose : BoundInstruction := ⟨after.slots, .chooseAmassArmy action after.op, after.outer, after.sticker⟩
    return ({started with resolutionPrompt := some {prompt with remaining := prompt.remaining ++ [choose]}}, none)
  return chooseAmassedArmy book started origin action after

end Qedh
