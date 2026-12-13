import Qedh.Model

namespace Qedh

/-- CR 701.35a. Each detention lasts until the next turn of the resolving
spell or ability's controller and belongs to this permanent incarnation. -/
def Card.detain (c : Card α) (controller : Player) : Card α :=
  if c.place.zone c.owner == .battlefield && !c.combatEffects.contains (.detainedBy controller) then
    {c with combatEffects := .detainedBy controller :: c.combatEffects}
  else c

def Card.isDetained (c : Card α) : Bool :=
  c.combatEffects.any fun | .detainedBy _ => true | _ => false

end Qedh
