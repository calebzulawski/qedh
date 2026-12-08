import Qedh.Model

namespace Qedh

def Face.isSiege (f : Face α) : Bool :=
  f.types.contains .battle && f.subtypes.contains (.classified .battle "Siege")

/-- CR 310.9a, 310.12a. The printed edition has one battle subtype. Both
choices have a unique answer in a duel. -/
def Face.duelProtector? (f : Face α) (controller : Player) : Option Player :=
  if f.types.contains .battle then some (if f.isSiege then controller.opponent else controller) else none

/-- CR 310.9b–e, 508.5. A battle's designation takes precedence even if
the permanent is also a planeswalker. -/
def Object.defendingPlayer? (o : Object α) : Option Player :=
  if o.zone != .battlefield then none
  else if o.values.face.types.contains .battle then o.card.protector
  else if o.values.face.types.contains .planeswalker then o.values.controller else none

theorem Object.battle_defended_by_protector (o : Object α) (field : o.zone = .battlefield)
    (battle : CardType.battle ∈ o.values.face.types) : o.defendingPlayer? = o.card.protector := by
  simp [defendingPlayer?,field,battle]

theorem protector_clears_on_zone_change (c : Card α) (dst : Place) :
    (c.enter dst).protector = none := rfl

end Qedh
