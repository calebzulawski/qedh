import Qedh.Model

namespace Qedh

/-- CR 702.164a–b. Each occurrence on the derived face contributes its own
number, including repeated occurrences with the same number. -/
def Face.totalToxicValue (face : Face α) : Nat :=
  (face.keywords.filterMap fun | .toxic amount => some amount | _ => none).sum

/-- CR 702.164c. Only combat damage by a creature to a player uses toxic. -/
def DamageEvent.toxicPoison (hit : DamageEvent α) : Nat :=
  match hit.target, hit.characteristics with
  | .player _, some source =>
    if hit.combat && source.values.face.types.contains .creature then source.values.face.totalToxicValue else 0
  | _, _ => 0

end Qedh
