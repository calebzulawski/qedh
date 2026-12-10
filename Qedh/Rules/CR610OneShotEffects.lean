import Qedh.Rules.CR603Events

namespace Qedh

/-- CR 610.3c. A battlefield return uses the owner unless the instruction
names a controller. Private zones still belong to the original owner. -/
def Zone.returnPlace? (zone : Zone) (owner : Player) (under : Option Player) : Option Place :=
  match zone with
  | .battlefield => some (.battlefield (under.getD owner))
  | .hand _ => some .hand | .graveyard _ => some .graveyard | .library _ => some .library
  | .exile => some .exile | .command => some .command | .ante => some .ante
  | .stack => none

theorem Zone.battlefield_return (owner : Player) (override : Option Player) :
    Zone.battlefield.returnPlace? owner override = some (.battlefield (override.getD owner)) := rfl

/-- CR 610.3a–b. The permanent named by the until clause must still be the
same battlefield object. A new generation never reopens that interval. -/
def moveUntilDeparture [DecidableEq α] (book : Rulebook α) (s : State α) (r : Ref)
    (to : MoveDestination) (untilLeaves : Ref) (under : Option Player) : State α × Option Ref := Id.run do
  if !(s.board.lookup untilLeaves).any (·.zone == .battlefield) then return (s,none)
  let some object := s.board.lookup r | return (s,none)
  let some back := object.zone.returnPlace? object.card.owner under | return (s,none)
  let moved := s.moveToTop object.ref to.place
  let moved := match moved.publicSuccessor? object.ref with
    | some arrival => {moved with zoneReturns := moved.zoneReturns ++ [⟨untilLeaves,arrival,back⟩]}
    | none => moved
  let after := recordDeparture book s.board moved object.ref
  return (after,after.publicSuccessor? object.ref)

theorem moveUntilDeparture_after_event [DecidableEq α] (book : Rulebook α) (s : State α)
    (r : Ref) (to : MoveDestination) (boundary : Ref) (under : Option Player)
    (ended : (s.board.lookup boundary).any (·.zone == .battlefield) = false) :
    moveUntilDeparture book s r to boundary under = (s,none) := by simp [moveUntilDeparture,ended]

/-- Exile the bound object for this interval. The move supplies a new object
reference to any following instruction through the ordinary result binder. -/
def Instruction.exileUntilLeaves (object permanent : ObjectOperand slots) : Instruction slots :=
  .withResult (.moveUntilLeaves object .exile permanent) .nothing

end Qedh
