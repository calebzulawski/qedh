import Qedh.Rules.CR701Reveal
import Qedh.Rules.CR701Scry
import Qedh.Rules.CR608PermanentActions

namespace Qedh

private def moveExploredCard [DecidableEq α] (book : Rulebook α) (s : State α)
    (player : Player) (card : Ref) (destination : Place) : State α :=
  if (s.board.lookup card).any (·.zone == .library player) then
    recordCardDepartures book s (s.moveToTop card destination) [card]
  else s

/-- CR 701.44a–b. Move the revealed incarnation if the action requires it,
then publish the completed exploration even if an instruction was impossible. -/
def completeExploration [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (event : ExploreEvent) (inspection : Option Nat) (bury : Bool) : State α :=
  let moved := match event.revealed with
    | .land card => moveExploredCard book s event.player card .hand
    | .nonland card => if bury then moveExploredCard book s event.player card .graveyard else s
    | .empty => s
  let board := moved.board
  let known := if (board.lookup event.object).isSome then [] else
    (origin.battlefieldInformation? moved event.object).toList
  let completed := recordEventOn book board moved (.explored event) known
  inspection.elim completed completed.finishInspection

private def exploreOne [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (explorer : Ref) (remaining : List Ref) : State α := Id.run do
  let some object := origin.battlefieldInformation? s explorer | return s
  let player := object.controllerOrOwner
  let some card := (s.lookAtTop player 1).cards.head?.bind s.board.lookup |
    return completeExploration book (placePermanentActionCounters book s explorer player 1) origin
      ⟨explorer, player, .empty⟩ none false
  let (revealed, inspection) := beginInspection book s origin.id .everyone player [card.ref]
  if card.values.face.types.contains .land then
    return completeExploration book revealed origin ⟨explorer,player,.land card.ref⟩ (some inspection) false
  let counted := placePermanentActionCounters book revealed explorer player 1
  let event : ExploreEvent := ⟨explorer,player,.nonland card.ref⟩
  let branch := fun bury =>
    ChoiceContinuation.instructions [⟨[], .finishExplore event inspection bury remaining, ⟨[],rfl⟩, none⟩]
  return {counted with resolutionPrompt := some ⟨player,
    .instructionChoice (.yesNo ⟨[(true,branch true),(false,branch false)]⟩),origin,[]⟩}

private def exploreBatch [DecidableEq α] (book : Rulebook α) (origin : StackObject α)
    (s : State α) (remaining : List Ref) : State α :=
  runPermanentActionBatch origin (fun state => exploreOne book state origin)
    (fun r later => ⟨[], .exploreNext r later, ⟨[],rfl⟩, none⟩) remaining.length s remaining

def beginExplore [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (objects : List Ref) : State α :=
  let remaining := objects.eraseDups
  exploreBatch book origin s remaining

def chooseExplorer [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (object : Ref) (remaining : List Ref) : State α :=
  let next := exploreOne book s origin object remaining
  if next.resolutionPrompt.isSome || next.outcome.isSome then next else
    exploreBatch book origin next remaining

def finishExploreChoice [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (event : ExploreEvent) (inspection : Nat) (bury : Bool) (remaining : List Ref) : State α :=
  exploreBatch book origin
    (completeExploration book s origin event (some inspection) bury) remaining

theorem beginExplore_empty [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α) :
    beginExplore book s origin [] = s := rfl

end Qedh
