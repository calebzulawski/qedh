import Qedh.Rules.CR603Events

namespace Qedh

/-- CR 702.26g–h. Follow attachment links once per possible level. Each
round adds distinct objects, so the closure is finite even with cycles. -/
private def attachedCohort (links : List (Ref × Ref)) (roots : List Ref) : List Ref :=
  let rec extend (current : List Ref) : Nat → List Ref
    | 0 => current
    | n + 1 =>
      let added := links.filterMap fun (child, host) =>
        if current.contains host && !current.contains child then some child else none
      if added.isEmpty then current else extend (current ++ added) n
  extend roots links.length

private def Board.phasingAttachments (board : Board α) : List (Ref × Ref) :=
  board.filterMap fun o => do
    let face := o.values.face
    guard (o.zone == .battlefield && (face.isAura || face.isEquipment || face.isFortification))
    let host ← o.card.attachedTo
    return (o.ref, host)

private def State.phasedPermanents (s : State α) : List (Ref × PhasedOut) :=
  s.cards.zipIdx.filterMap fun (c, slot) => do
    guard (!c.ceased && c.place.zone c.owner == .battlefield)
    let phase ← c.phasedOut
    return (⟨slot, c.generation⟩, phase)

private def State.hasPhysicalPermanent (s : State α) (r : Ref) : Bool :=
  (s.cards[r.slot]?).any fun c => !c.ceased && c.generation == r.generation && c.place.zone c.owner == .battlefield

private def State.phaseStatusChanges (s : State α) (before : Board α)
    (outgoing : List (Ref × PhasedOut)) (incoming : List Ref) : State α :=
  let leaving := outgoing.map Prod.fst
  let hidden := s.rememberSources before leaving
  let departures := if s.window == .resolving then (leaving.filterMap before.lookup) ++ s.resolutionDepartures
    else s.resolutionDepartures
  let cards := hidden.cards.mapIdx fun slot c =>
    let r : Ref := ⟨slot, c.generation⟩
    if let some phase := outgoing.lookup r then {c with phasedOut := some phase}
    else if incoming.contains r then
      -- CR 702.26i. A direct attachment returns with its exact former host
      -- if that incarnation remains on the battlefield, even if hidden.
      let attachment := c.attachment.filter fun link =>
        match link.target with
        | .object host => s.hasPhysicalPermanent host
        | .player _ => true
      {c with attachment, phasedOut := none}
    else c
  {hidden with cards, resolutionDepartures := departures}

/-- CR 502.1, 702.26. Both directions are determined on the original
position. The simultaneous status update leaves the zone incarnations intact. -/
def State.applyPhasing [DecidableEq α] (s : State α) (book : Rulebook α)
    (phaseOut phaseIn : List Ref) : State α :=
  if phaseOut.isEmpty && phaseIn.isEmpty then s else
    let before := s.board
    let links := before.phasingAttachments
    let roots := (before.filter fun o => o.zone == .battlefield && phaseOut.contains o.ref).map Object.ref
    let leaving := attachedCohort links roots
    let outgoing := (before.filter fun o => leaving.contains o.ref).map fun o =>
      (o.ref, ⟨o.controllerOrOwner, (links.lookup o.ref).filter leaving.contains⟩)
    let phased := s.phasedPermanents
    let returning := (phased.filter fun (r, phase) => phase.indirectHost.isNone && phaseIn.contains r).map Prod.fst
    let indirect := phased.filterMap fun (r, phase) => phase.indirectHost.map (r, ·)
    let incoming := attachedCohort indirect returning
    if outgoing.isEmpty && incoming.isEmpty then s else
      let changed := s.observeTransition (s.phaseStatusChanges before outgoing incoming)
      let after := {changed with cards := (incoming.foldl State.reissuePreparedCopy changed).cards}
      let board := after.board
      let departures := outgoing.map fun (r, phase) => GameEvent.phased .out r phase.controller
      let arrivals := incoming.filterMap fun r => (board.lookup r).map (fun o => GameEvent.phased .in_ r o.controllerOrOwner)
      recordEventBatchOn book board after (departures ++ arrivals) before

theorem State.applyPhasing_effects_subset [DecidableEq α] (s : State α) (book : Rulebook α)
    (phaseOut phaseIn : List Ref) : (s.applyPhasing book phaseOut phaseIn).effects ⊆ s.effects := by
  unfold applyPhasing
  split
  · exact List.Subset.refl _
  · dsimp only
    split
    · exact List.Subset.refl _
    · exact State.expireDurations_subset _

/-- CR 302.6, 702.26d. Record turn-start control before the phasing
event can change which continuous effects apply. -/
private def State.stampTurnStartControl (s : State α) : State α :=
  if s.turnPhases.stepStart != .ordinary then s else
    let visible := s.mapObjects fun o =>
      if o.zone == .battlefield && o.values.controller == some s.active then
        {o.card with controlledSinceTurnBegan := some s.active}
      else o.card
    let cards := visible.map fun c =>
      if c.phasedOut.any (·.controller == s.active) then {c with controlledSinceTurnBegan := some s.active} else c
    {s with cards}

/-- CR 500.6, 502.1, 703.4a. Queue the step-beginning triggers, then
apply the untap step's one simultaneous phasing event. -/
def State.untapPhasing [DecidableEq α] (s : State α) (book : Rulebook α) : State α :=
  if s.phasingDone then s else
    let began := (recordEvent book s (.stepBegan s.active .untap s.turnPhases.stepStart)).stampTurnStartControl
    let out := (began.board.filter fun o =>
      o.zone == .battlefield && o.values.controller == some s.active && o.values.face.keywords.contains .phasing).map Object.ref
    let in_ := (began.phasedPermanents.filter fun (_, phase) => phase.controller == s.active).map Prod.fst
    {began.applyPhasing book out in_ with phasingDone := true}

theorem State.untapPhasing_effects_subset [DecidableEq α] (s : State α) (book : Rulebook α) :
    (s.untapPhasing book).effects ⊆ s.effects := by
  unfold untapPhasing
  split
  · exact List.Subset.refl _
  · apply (State.applyPhasing_effects_subset _ _ _ _).trans
    unfold State.stampTurnStartControl
    split <;> exact List.Subset.refl _

end Qedh
