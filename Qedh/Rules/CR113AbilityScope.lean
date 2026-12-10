import Qedh.Abilities

namespace Qedh

/-- CR 113.6b–c. Check a stated location against the scope on the ability. -/
def AbilityScope.includes (scope : AbilityScope) (location : AbilityLocation) : Bool :=
  let inZones := fun (zs : List ZoneKind) => match location with
    | .zone z => zs.contains z
    | .beforeGame | .outsideGame => false
  match scope with
  | .only zs => inZones zs
  | .except zs => !inZones zs

end Qedh
