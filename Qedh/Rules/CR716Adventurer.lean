import Qedh.Rules.CR400Zones

namespace Qedh

/-- CR 716.3d. The successful Adventure grants permission to its controller
only if the physical card reaches exile through this move. -/
def finishAdventure (s : State α) (spell : Object α) : State α :=
  let moved := s.moveToTop spell.ref .exile
  moved.edit spell.ref.next fun c =>
    if c.kind == .card && c.place == .exile then {c with adventuredFor := some spell.controllerOrOwner} else c

end Qedh
