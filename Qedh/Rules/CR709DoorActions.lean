import Qedh.Rules.CR709SplitCards
import Qedh.Rules.CR603Events

namespace Qedh

/-- CR 709.5h–i. Update the designations in one event, then look for triggers
on the board with the newly unlocked text. -/
def State.setRoomDoors? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (room : Ref) (doors : UnlockedDoors) : Option (State α) := do
  let o ← s.board.lookup room
  guard (o.zone == .battlefield && o.values.room.isSome && o.card.unlockedDoors != doors)
  let next := s.edit room fun c => {c with unlockedDoors := doors}
  return recordEvent book (s.observeTransition next) (.roomDoorsChanged ⟨room, p, o.card.unlockedDoors, doors⟩)

/-- CR 709.5f–g. Both resolution choices and the paid action operate
on the same live designation. -/
def State.changeRoomDoor? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (room : Ref) (change : DoorChange) (door : Door) : Option (State α) := do
  let o ← s.board.lookup room
  guard ((o.roomDoorOptions change).contains door)
  s.setRoomDoors? book p room (o.card.unlockedDoors.set door (change == .unlock))

end Qedh
