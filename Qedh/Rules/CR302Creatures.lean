import Qedh.Rules.CR613Layers

namespace Qedh

/-- CR 302.6. Continuous control matters even when the permanent was not a creature at the start of the turn. -/
def Object.canUseCreatureSymbols (o : Object α) (p : Player) :=
  !o.values.face.types.contains .creature || o.card.controlledSinceTurnBegan == some p || o.values.face.keywords.contains .haste

/-- A change away from the recorded controller ends that tenure immediately. Returning control during the same turn cannot restore it. -/
def State.observedControlCards (prior s : State α) : List (Card α) := Id.run do
  let tracksControl := fun (e : Effect α) => e.anyChange fun | .setController _ => true | _ => false
  if !prior.effects.any tracksControl && !s.effects.any tracksControl then return s.cards
  return s.mapObjects fun o =>
    if o.card.controlledSinceTurnBegan.isSome && o.values.controller != o.card.controlledSinceTurnBegan then
      {o.card with controlledSinceTurnBegan := none} else o.card

end Qedh
