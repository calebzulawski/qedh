import Qedh.Rules.CR614ZoneChanges

namespace Qedh

/-- CR 400.1. Each player has three zones of their own. Graveyards are
public even though each belongs to one player. -/
def Zone.holder? : Zone → Option Player
  | .hand p | .library p | .graveyard p => some p
  | _ => none

theorem Zone.identity_iff (a b : Zone) :
    a = b ↔ a.kind = b.kind ∧ a.holder? = b.holder? := by
  cases a <;> cases b <;> simp [kind, holder?]

theorem Zone.hidden_iff (z : Zone) :
    z.isPublic = false ↔ z.kind = .hand ∨ z.kind = .library := by
  cases z <;> simp [isPublic,kind]

/-- CR 400.3. An instruction specifying a seat's library, hand or graveyard
sends the card to its owner's corresponding zone. Library insertion is on top. -/
def MoveDestination.ofZone? : Zone → Option MoveDestination
  | .hand _ => some .ownersHand
  | .graveyard _ => some .ownersGraveyard
  | .library _ => some .ownersLibrary
  | .exile => some .exile
  | _ => none

def MoveDestination.place : MoveDestination → Place
  | .exile => .exile
  | .ownersGraveyard => .graveyard
  | .ownersHand => .hand
  | .ownersLibrary => .library

theorem MoveDestination.to_owners_zone (which : PrivateZone) (requested owner : Player) :
    ((ofZone? (which.ofPlayer requested)).map (fun dest => dest.place.zone owner)) = some (which.ofPlayer owner) := by
  cases which <;> rfl

def State.edit (s : State α) (r : Ref) (f : Card α → Card α) : State α :=
  { s with cards := s.cards.modify r.slot fun c => if !c.ceased && c.generation == r.generation then f c else c }

/-- Both kinds of stack object use the same positions. Lower positions resolve first. -/
def State.makeRoomAtTop (s : State α) (z : Zone) : State α :=
  { s with
    cards := s.cards.map fun c =>
      if !c.ceased && c.place.zone c.owner == z then { c with position := c.position + 1 } else c
    stackAbilities := if z == .stack then
      s.stackAbilities.map (fun a => { a with position := a.position + 1 }) else s.stackAbilities }

/-- The exception only follows one step to this card's own graveyard. -/
def State.arrivedInGraveyard (s : State α) (old : Ref) : Bool :=
  (s.cards[old.slot]?).any fun c => !c.ceased && c.generation == old.next.generation && c.place == .graveyard

/-- The old board identifies all Auras on this host, even in a simultaneous
departure. The post-event state identifies the ones already in their graveyards. -/
def State.enchantingAtDeparture (s : State α) (before : Board α) (event : GameEvent) : List EnchantingAura :=
  match event with
  | .leftBattlefield host .. | .sacrificed _ host .. | .died host => before.filterMap fun o =>
    if o.zone == .battlefield && o.values.face.isAura && o.card.attachedTo == some host then
      some ⟨o.ref, o.card.attachmentTimestamp, s.arrivedInGraveyard o.ref⟩ else none
  | _ => []

/-- Each receipt identifies the unattached Aura that actually entered its
graveyard under CR 704.5m, and the last attachment of that generation. -/
def EnchantingAura.observeOrphans (receipts : List (Ref × Nat)) (a : EnchantingAura) : EnchantingAura :=
  {a with arrivedInGraveyard := a.arrivedInGraveyard || receipts.contains (a.original, a.attachmentTime)}

theorem EnchantingAura.follows_iff (a : EnchantingAura) (receipts : List (Ref × Nat)) :
    (a.observeOrphans receipts).current = a.original.next ↔
      a.arrivedInGraveyard = true ∨ (a.original,a.attachmentTime) ∈ receipts := by
  have distinct : a.original ≠ a.original.next := by
    intro h
    have := congrArg Ref.generation h
    simp [Ref.next] at this
  cases h : a.arrivedInGraveyard <;> simp [observeOrphans,current,distinct,h]

def AbilityInstance.enchantingRef? (a : AbilityInstance α) (original : Ref) : Option Ref :=
  (a.enchantingAuras.find? (·.original == original)).map EnchantingAura.current

/-- Capture the subject immediately before departure, including characteristics changed since the trigger fired. -/
def AbilityInstance.rememberSubject (a : AbilityInstance α) (before : Board α) (r : Ref) : AbilityInstance α :=
  if a.origin.subject? == some r || a.origin.blockingPartner? == some r || a.origin.publicArrival? == some r ||
      a.costTaps.contains r || a.declaredCost.any (fun d => d.zoneChanges.any (fun move => move.identity? .after == some r)) ||
      a.enchantingAuras.any (·.current == r) || a.delayed.any (fun d => d.alternatives.any fun e =>
        e.subject? == some r || e.publicArrival? == some r) then
    match before.lookup r with
    | some o =>
      let revealed := match a.origin with
        | .trigger _ (.revealed _ card) _ => card == r
        | _ => false
      if o.zone.isPublic || revealed then a.rememberObject o else a
    | none => a
  else a

theorem AbilityInstance.rememberSubject_of_public (a : AbilityInstance α) (b : Board α) (r : Ref) (o : Object α)
    (named : a.origin.subject? = some r) (found : b.lookup r = some o) (visible : o.zone.isPublic = true) :
    (a.rememberSubject b r).lastKnown.lookup o.ref = some o := by simp [rememberSubject,named,found,visible]

theorem AbilityInstance.remember_tap_payment (a : AbilityInstance α) (b : Board α) (o : Object α)
    (paid : o.ref ∈ a.costTaps) (found : b.lookup o.ref = some o) (visible : o.zone.isPublic = true) :
    (a.rememberSubject b o.ref).lastKnown.lookup o.ref = some o := by simp [rememberSubject,paid,found,visible]

def State.paymentObjects (s : State α) (spell : Ref) : Board α :=
  (s.spellPaymentObjects.lookup spell).getD []

def State.setPaymentObjects (s : State α) (spell : Ref) (objects : Board α) : State α :=
  let others := s.spellPaymentObjects.filter (·.1 != spell)
  {s with spellPaymentObjects := if objects.isEmpty then others else (spell, objects) :: others}

/-- CR 608.2h, 707.10. The current derived spell and its copiable face
are separate observations. Either can change while the spell is on the stack. -/
def State.spellCopySource? (s : State α) (r : Ref) (before : Option (Board α) := none) :
    Option (SpellCopySource α) := do
  let board := match before with | some b => b | none => s.board
  let spell ← board.lookup r
  guard (spell.zone == .stack)
  let values ← s.copiableValues? r
  return ⟨spell, values.face, s.paymentObjects r, values.room, values.inset⟩

/-- Keep last known information only for objects referenced by a waiting or
stacked ability. A later object in the same slot has a different generation. -/
def State.rememberSources (s : State α) (before : Board α) (leaving : List Ref) : State α :=
  let retain := fun (objects : Board α) => objects.map fun o =>
    if leaving.contains o.ref then (before.lookup o.ref).getD o else o
  let departed := Thunk.mk fun _ => leaving.filterMap fun r => (s.spellCopySource? r (some before)).map (r, ·)
  let remember := fun (a : AbilityInstance α) =>
    let a := if leaving.contains a.source then ((before.lookup a.source).map a.rememberSource).getD a else a
    let a := if let some r := a.origin.triggeringSpell? then
      let copy := (if leaving.contains r then departed.get.lookup r else none) <|> a.departedSpell
      {a with departedSpell := copy.map (fun info => {info with payments := retain info.payments})}
    else a
    leaving.foldl (fun saved r => saved.rememberSubject before r) a
  let delayed := s.delayedAbilities.map fun d =>
    if leaving.contains d.source.ref then {d with source := (before.lookup d.source.ref).getD d.source} else d
  let payments := s.spellPaymentObjects.map fun (spell,objects) => (spell, retain objects)
  { s with spellPaymentObjects := payments, delayedAbilities := delayed, waiting := s.waiting.map remember
           stackAbilities := s.stackAbilities.map (fun e => { e with ability := remember e.ability }) }

/-- CR 400.7a, 112.4. Resolving instructions fix their recipients by reference.
Carry that selection to the permanent as the spell enters. Keep its duration,
timestamp and originating stack object. Static effects continue to use their selectors. -/
def Effect.followPermanentSpell (old next : Ref) (e : Effect α) : Effect α :=
  if e.resolvedFrom.isNone then e else Id.run do
    let replace := fun r => if r == old then next else r
    let selector := match e.selector with
      | .ref r => .ref (replace r)
      | .refs rs => .refs (rs.map replace)
      | other => other
    let duration := match e.duration with
      | .asLongAs (.controls r p) =>
        if selector != e.selector then .asLongAs (.controls (replace r) p) else e.duration
      | other => other
    return {e with selector, duration}

/-- CR 400.4, 111.8. Check the proposed move before changing the state.
Simultaneous moves can all use the characteristics before their shared event. -/
def State.moveDestination? (s : State α) (r : Ref) (to : Place) (before : Option (Board α) := none) :
    Option (Card α × Place) := Id.run do
  let some card := s.cards[r.slot]? | return none
  let fromZone := card.place.zone card.owner
  if card.phasedOut.isSome || card.ceased || card.generation != r.generation || (card.isToken && fromZone != .battlefield) then return none
  let to := s.destinationAfterReplacements r to before
  let toZone := to.zone card.owner
  if toZone == .battlefield || fromZone == .command then
    let some o := (match before with | some b => b | none => s.board).lookup r | return none
    let types := o.values.face.types
    if toZone == .battlefield && (card.kind == .emblem || types.any [CardType.instant, .sorcery].contains) then return none
    if fromZone == .command && toZone != .command &&
        types.any [CardType.conspiracy, .phenomenon, .plane, .scheme, .vanguard].contains then return none
  return some (card,to)

/-- CR 400.7. Insert at the top of the destination while preserving the
relative order of every other object in the zone. -/
def State.moveToTop (s : State α) (r : Ref) (to : Place) (castingChoice : Option CastingChoice := none)
    (before : Option (Board α) := none) : State α := Id.run do
  let some (card,to) := s.moveDestination? r to before | return s
  let fromZone := card.place.zone card.owner
  let toZone := to.zone card.owner
  if fromZone == toZone && toZone != .exile && toZone != .command then
    match toZone with
    | .library _ | .graveyard _ | .stack =>
      return (s.makeRoomAtTop toZone).edit r fun c => {c with position := 0}
    | _ => return s
  let st := if s.waiting.isEmpty && s.stackAbilities.isEmpty && s.delayedAbilities.isEmpty && s.spellPaymentObjects.isEmpty then s else
    s.rememberSources (match before with | some b => b | none => s.board) [r]
  let st := if (fromZone.isPublic || s.hasInspection r) && s.window == .resolving then
    match (match before with | some b => b | none => s.board).lookup r with
    | some old => {st with resolutionDepartures := old :: st.resolutionDepartures}
    | none => st
    else st
  let st := {st with spellPaymentObjects := if fromZone == Zone.stack && s.window != Window.resolving then
    st.spellPaymentObjects.filter (·.1 != r) else st.spellPaymentObjects}
  let moved := (st.makeRoomAtTop (to.zone card.owner)).edit r (fun c => c.enter to (castingChoice := castingChoice) (firstStickerTime := s.nextEffectTimestamp+1) (objectTimestamp := s.nextEffectTimestamp))
  let detaches := fun (c : Card α) => c.phasedOut.isNone && c.attachedTo == some r
  if s.cards.any detaches then
    return {moved with cards := moved.cards.map fun c => if detaches c then {c with attachment := none} else c}
  return moved

/-- CR 400.12. An instruction addressing a zone addresses its current cards. -/
def Board.zoneCards (board : Board α) (zone : Zone) : List Ref :=
  ((board.inZone zone).filter (·.card.kind == .card)).map Object.ref

/-- Check all destinations against one position before any choice or move.
Repeated requests for the same move collapse. Conflicting requests for
one object cannot both be performed. -/
def State.planZoneMoves (s : State α) (board : Board α) (requests : List (Ref × Place)) : List PlannedZoneMove :=
  let distinct := requests.eraseDups
  distinct.filterMap fun (r, destination) => do
    guard (!distinct.any (fun (other, to) => other == r && to != destination))
    guard ((board.lookup r).isSome)
    let (c, actual) ← s.moveDestination? r destination (some board)
    return ⟨r, c.owner, actual, c.kind == .card⟩

/-- Every derived reference names the actual generation in its physical slot. -/
theorem State.card_of_board_ref (s : State α) {r : Ref} (member : r ∈ s.board.map Object.ref) :
    ∃ c, s.cards[r.slot]? = some c ∧ c.generation = r.generation := by
  rw [s.board_refs] at member
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp member
  obtain ⟨⟨c,i⟩, hc, visible⟩ := List.mem_filterMap.mp ho
  dsimp only at visible
  split at visible
  · contradiction
  · cases visible
    exact ⟨c, List.mk_mem_zipIdx_iff_getElem?.mp hc, rfl⟩

/-- CR 400.7. No derived board, including a board under continuous effects, can
contain the old object alongside the next incarnation of that card. -/
theorem State.stale_of_successor (s : State α) (r : Ref) {o : Object α}
    (found : s.board.lookup r.next = some o) : s.board.lookup r = none := by
  have eqRef : o.ref = r.next := eq_of_beq (List.find?_some (p := fun obj : Object α => obj.ref == r.next) found)
  obtain ⟨c,hc,hg⟩ := s.card_of_board_ref (eqRef ▸ List.mem_map_of_mem (f := Object.ref) (List.mem_of_find?_eq_some found))
  apply List.find?_eq_none.mpr
  intro other member same
  have eqOld : other.ref = r := eq_of_beq same
  obtain ⟨old,ho,go⟩ := s.card_of_board_ref (eqOld ▸ List.mem_map_of_mem (f := Object.ref) member)
  change s.cards[r.slot]? = some c at hc
  rw [hc] at ho
  cases ho
  change c.generation = r.generation + 1 at hg
  omega

/-- Inspect the outcome of one attempted move of a live object. Blocked moves,
reordering within a zone, and moves into a hidden zone supply no public result. -/
def State.publicSuccessor? (after : State α) (old : Ref) : Option Ref := do
  let o ← after.board.lookup old.next
  if o.zone.isPublic then some old.next else none

theorem State.publicSuccessor_iff (s : State α) (old newRef : Ref) :
    s.publicSuccessor? old = some newRef ↔
      old.next = newRef ∧ ∃ o, s.board.lookup old.next = some o ∧ o.zone.isPublic = true := by
  cases h : s.board.lookup old.next with
  | none => simp [publicSuccessor?,h]
  | some o => cases visible : o.zone.isPublic <;> simp [publicSuccessor?,h,visible]

theorem State.stale_of_publicSuccessor (s : State α) (old newRef : Ref)
    (bound : s.publicSuccessor? old = some newRef) : s.board.lookup old = none := by
  obtain ⟨_,o,found,_⟩ := (s.publicSuccessor_iff old newRef).mp bound
  exact s.stale_of_successor old found

/-- CR 702.170c/d. A designation belongs to this generation of the card in exile.
An exile effect may designate the card independently of any printed plot ability. -/
def State.markPlotted (s : State α) (r : Ref) : State α :=
  s.edit r fun c => if c.place == .exile && c.kind == .card && c.plottedOn.isNone then {c with plottedOn := some s.turn} else c

end Qedh
