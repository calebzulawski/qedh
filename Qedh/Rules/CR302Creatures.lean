import Qedh.Rules.CR613Layers

namespace Qedh

/-- CR 302.6. Continuous control matters even when the permanent was not a creature at the start of the turn. -/
def Object.canUseCreatureSymbols (o : Object α) (p : Player) :=
  !o.values.face.types.contains .creature || o.card.controlledSinceTurnBegan == some p || o.values.face.keywords.contains .haste

private def Ability.changesControl : Ability α → Bool
  | .continuous rule _ => rule.change == .gainControl || rule.additional.contains .gainControl
  | _ => false

/-- Later layers cannot change controllers. If neither a stored effect nor
an ability can supply a control change, the controller comes from the place. -/
private def State.hasControlEffects (s : State α) : Bool :=
  let canChange := s.effects.any (fun e =>
    e.anyChange (fun | .setController _ => true | _ => false) || e.supplies Ability.changesControl)
  canChange || s.cards.any fun c =>
    !c.ceased && c.characteristicFace.abilities.any Ability.changesControl

/-- An acquisition already observed inside a larger transition keeps its
original time, even if an upkeep began later in that transition. -/
private def Card.recordAcquisition (c : Card α) (previous : Option (Card α)) (p : Player)
    (upkeeps : Nat) : Card α :=
  let stamp := c.controlAcquired p
  let older := previous.bind (fun before => before.controlAcquired p)
  let acquired := if stamp.isSome && stamp != older then c.controlAcquired
    else c.controlAcquired.set p (some upkeeps)
  {c with controlAcquired := acquired, controlledSinceTurnBegan := c.controlledSinceTurnBegan.filter (· == p)}

private def State.observeDerivedControl (prior s : State α) : List (Card α) :=
  let old := prior.board
  let physical := prior.cards.toArray
  let cards := s.board.foldl (init := s.cards.toArray) fun cards o => Id.run do
    if o.zone != .battlefield then return cards
    let some controller := o.values.controller | return cards
    let previous := (old.lookup o.ref).filter (·.zone == .battlefield)
    let hidden := physical[o.ref.slot]?.filter fun c =>
      !c.ceased && c.generation == o.ref.generation && c.phasedOut.isSome
    let oldController := (previous.bind (·.values.controller)) <|> (hidden.bind fun c => c.phasedOut.map (·.controller))
    if oldController == some controller then
      if o.card.controlledSinceTurnBegan.any (· != controller) then
        return cards.setIfInBounds o.ref.slot {o.card with controlledSinceTurnBegan := none}
      return cards
    return cards.setIfInBounds o.ref.slot
      (o.card.recordAcquisition ((previous.map (·.card)) <|> hidden) controller (s.upkeepsStarted controller))
  cards.toList

/-- CR 302.6, 702.30a. Compare the derived controllers of the same battlefield
incarnation. An inner transition's recorded acquisition predates its enclosing
transition and is retained, including at a step boundary. -/
def State.observedControlCards (prior s : State α) : List (Card α) :=
  if prior.hasControlEffects || s.hasControlEffects then prior.observeDerivedControl s else
    let old := prior.cards.toArray
    s.cards.mapIdx fun slot c => Id.run do
      let .battlefield p := c.place | return c
      if c.ceased || c.phasedOut.isSome then return c
      let previous := old[slot]?.filter fun before =>
        !before.ceased && before.generation == c.generation && before.place.zone before.owner == .battlefield
      if previous.any (fun before => (before.phasedOut.map (·.controller)).getD p == p && before.place == c.place) then
        return c
      return c.recordAcquisition previous p (s.upkeepsStarted p)

/-- Tapping and untapping keep the same physical permanents. Their derived
controllers can still change when a continuous effect uses tap status. -/
def State.observeControlAfterStatusChange (prior next : State α) : State α :=
  if prior.hasControlEffects || next.hasControlEffects then
    {next with cards := prior.observeDerivedControl next} else next

def State.cameUnderControlSincePreviousUpkeep (s : State α) (o : Object α) (p : Player) : Bool :=
  let stamp := (o.card.controlAcquired p).orElse
    (fun _ => if o.values.controller == some p then some 0 else none)
  o.zone == .battlefield && stamp.any (fun acquired => s.upkeepsStarted p - 1 ≤ acquired)

end Qedh
