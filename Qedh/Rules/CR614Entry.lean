import Qedh.World

namespace Qedh

def EntryCondition.holds (before : Board α) (controller : Player) (condition : EntryCondition) : Bool :=
  let count (f : ObjectFilter) := (before.filter fun o => o.zone == .battlefield &&
    o.values.controller == some controller && f.matches before o).length
  match condition with
  | .always => true
  | .controlsAtLeast n f => decide (count f ≥ n)
  | .controlsAtMost n f => decide (count f ≤ n)

/-- Restrictions from existing permanents are active before entry. Of the
entrant's own restrictions, only those affecting itself alone apply here. -/
def entryForbidden [DecidableEq α] (book : Rulebook α) (before prospective : Board α)
    (original : Option (Object α)) (entrant : Object α) : Bool :=
  let forbids := fun (source : Object α) (self : Bool) =>
    source.values.face.abilities.any fun ability => match source.activeText? book ability with
    | some (.staticRules rules) => rules.prohibitions.any fun
      | .enter rule => rule.onlySelf == self &&
        entrant.values.controller.any (rule.controllers.includes source.controllerOrOwner) &&
        rule.entrant.matches prospective entrant &&
        rule.origin.all (fun f => original.any (f.matches before))
      | _ => false
    | _ => false
  forbids entrant true || before.any (fun o => forbids o false)

end Qedh
