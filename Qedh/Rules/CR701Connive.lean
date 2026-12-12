import Qedh.Rules.CR121Draw
import Qedh.Rules.CR608PermanentActions

namespace Qedh

/-- CR 701.50a,d,f. The completed action follows the discard and any
counters the original incarnation can receive. -/
def completeConnivance [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (pending : PendingConnive) (nonlands : Nat) : State α :=
  let counted := placePermanentActionCounters book s pending.object pending.player nonlands
  let board := counted.board
  let known := if (board.lookup pending.object).isSome then [] else
    (origin.battlefieldInformation? counted pending.object).toList
  recordEventOn book board counted (.connived ⟨pending.object,pending.player,pending.amount,nonlands⟩) known

private def applyConniveDiscard [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (pending : PendingConnive) (cards : List Ref) : State α :=
  let after : NumberBody := ⟨[], .finishConnive pending .boundNumber, ⟨[],rfl⟩, none⟩
  let (discarded, nonlands) := prepareDiscard book s origin cards (some after)
  if discarded.resolutionPrompt.isSome || discarded.outcome.isSome then discarded else
    completeConnivance book discarded origin pending nonlands

/-- CR 701.50a,d, 609.3. Choose the required cards from the current hand
after all draws and replacement choices finish. A short hand is discarded in full. -/
private def offerConniveDiscard [DecidableEq α] (book : Rulebook α) (s : State α)
    (origin : StackObject α) (pending : PendingConnive) : State α :=
  let hand := (s.board.handCards pending.player).map Object.ref
  if hand.length ≤ pending.amount then applyConniveDiscard book s origin pending hand else
    let body : SelectionBody := ⟨[], .conniveSelected pending .boundObjects, ⟨[],rfl⟩, none⟩
    let choice := if pending.amount == 1 then InstructionChoice.bindObject hand body else
      .objects ⟨hand,pending.amount⟩ body
    {s with resolutionPrompt := some ⟨pending.player, .instructionChoice choice, origin, []⟩}

private def conniveOne [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (amount : Nat) (permanent : Ref) (remaining : List Ref) : State α := Id.run do
  let some object := origin.battlefieldInformation? s permanent | return s
  let pending : PendingConnive := ⟨permanent,object.controllerOrOwner,amount,remaining⟩
  let drawn := drawFor book s [pending.player] amount
  if drawn.outcome.isSome then return drawn
  if drawn.drawChoice.isSome then
    let after : BoundInstruction := ⟨[], .conniveDiscard pending, ⟨[],rfl⟩, none⟩
    return drawn.awaitDrawChoice origin [after]
  return offerConniveDiscard book drawn origin pending

private def conniveBatch [DecidableEq α] (book : Rulebook α) (origin : StackObject α)
    (s : State α) (amount : Nat) (remaining : List Ref) : State α :=
  runPermanentActionBatch origin (fun state => conniveOne book state origin amount)
    (fun r later => ⟨[], .conniveNext r amount later, ⟨[],rfl⟩, none⟩) remaining.length s remaining

private def continueConniveBatch [DecidableEq α] (book : Rulebook α) (origin : StackObject α)
    (s : State α) (amount : Nat) (remaining : List Ref) : State α :=
  if s.resolutionPrompt.isSome || s.outcome.isSome then s else conniveBatch book origin s amount remaining

/-- CR 701.50c,e. Skip a zero-sized action before choosing any permanent. -/
def beginConnive [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (objects : List Ref) (amount : Nat) : State α :=
  if amount == 0 then s else conniveBatch book origin s amount objects.eraseDups

def chooseConniver [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (permanent : Ref) (amount : Nat) (remaining : List Ref) : State α :=
  continueConniveBatch book origin (conniveOne book s origin amount permanent remaining) amount remaining

def conniveAfterDraw [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (pending : PendingConnive) : State α :=
  continueConniveBatch book origin (offerConniveDiscard book s origin pending) pending.amount pending.remaining

def conniveWithSelectedCards [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (pending : PendingConnive) (cards : List Ref) : State α :=
  continueConniveBatch book origin (applyConniveDiscard book s origin pending cards) pending.amount pending.remaining

def conniveAfterOrderedDiscard [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (pending : PendingConnive) (nonlands : Nat) : State α :=
  continueConniveBatch book origin (completeConnivance book s origin pending nonlands) pending.amount pending.remaining

theorem beginConnive_zero [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (objects : List Ref) : beginConnive book s origin objects 0 = s := rfl

end Qedh
