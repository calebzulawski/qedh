import Qedh.Rules.CR405Stack
import Qedh.Rules.CR506Combat

namespace Qedh

/-- A board and its noncard stack objects from the same game position. -/
structure TargetContext (α : Type) where
  board : Board α
  abilities : List (StackedAbility α) := []
  /-- An announcement or copy can check choices before it exists on the stack. -/
  proposedController : Option Player := none
  attackers : List (Ref × BlockStatus) := []
  attackDestinations : List (Ref × Target) := []
  blockers : List Ref := []
  proposedSource : Option (Object α) := none
  playerProtections : List PlayerProtection := []
  deriving DecidableEq, Repr

def State.targetContext (s : State α) : TargetContext α :=
  let b := s.board
  let attackers := s.attackingCreatures.filterMap fun r =>
    (combatant b s.active r).map fun _ => (r, s.statusOfAttacker s.pastBlockDeclarationPoint r)
  let destinations := attackers.filterMap fun (r,_) => (defendingTarget s b r).map (r, ·)
  {board := b, abilities := s.stackAbilities, attackers, attackDestinations := destinations,
    blockers := s.blockingCreatures, playerProtections := s.playerProtections}

instance : Coe (Board α) (TargetContext α) := ⟨fun board => {board}⟩

def Target.stackId? : Target → Option StackId
  | .object r => some (.spell r)
  | .ability id => some (.ability id)
  | .player _ => none

def TargetContext.lookup (ctx : TargetContext α) : StackId → Option (StackObject α)
  | .spell r => do
    let o ← ctx.board.lookup r
    guard (o.zone == .stack)
    return .spell o
  | .ability id => (ctx.abilities.find? (·.ability.id == id)).map StackObject.ability

/-- CR 115.9b. Inspect the current object of the chosen generation without
checking whether it would still be legal to choose it. -/
def TargetDescription.matches (ctx : TargetContext α) : TargetDescription → Target → Bool
  | .player p, .player who => p.all (· == who)
  | .object f, .object r => (ctx.board.lookup r).any (f.matches ctx.board)
  | .ability, .ability id => (ctx.lookup (.ability id)).isSome
  | _, _ => false

/-- Both targeting and resolution triggers inspect the same declared targets
and kind of object. At resolution the spell may require last known information. -/
def StackFilter.matchesEvent (ctx : TargetContext α) (event : SpellOrAbilityInfo)
    (spell : Option (Object α)) (controller : Option Player) : StackFilter → Bool
  | .any => true
  | .spell f => match event.subject with
    | .spell r => spell.any fun o => o.ref == r && f.matches ctx.board o
    | _ => false
  | .permanentSpell => match event.subject with
    | .spell r => spell.any fun o => o.ref == r && o.values.face.isPermanentSpell
    | _ => false
  | .controlledBy who => controller.any (fun p => who.includes p event.controller)
  | .activated => match event.subject with | .activated .. | .tapForMana .. => true | _ => false
  | .triggered => match event.subject with | .triggered .. | .delayed .. | .triggeredMana .. => true | _ => false
  | .targetCount n => event.targets.length == n
  | .targeting description => event.targets.any (description.matches ctx)
  | .targetingOnly description => match event.targets.eraseDups with
    | [t] => description.matches ctx t
    | _ => false
  | .both a b => a.matchesEvent ctx event spell controller && b.matchesEvent ctx event spell controller
  | .either a b => a.matchesEvent ctx event spell controller || b.matchesEvent ctx event spell controller

def StackFilter.matches (ctx : TargetContext α) (obj : StackObject α) (controller : Option Player) (f : StackFilter) :=
  f.matchesEvent ctx obj.resolutionEvent obj.spell? controller

/-- CR 115.2. Ordinary object descriptions in rules text denote permanents.
Use an explicit zone predicate for phrases like "target card in a graveyard". -/
def TargetSlot.permanent (condition : ObjectFilter := .any) : TargetSlot :=
  .object (ObjectDescription.permanent.select condition)

/-- CR 702.11b and 702.18a. Hexproof checks the controller of the incoming
spell or ability, including when a different player is choosing its new targets. -/
def Object.targetableBy (o : Object α) (controller : Option Player) : Bool :=
  if o.zone != .battlefield then true else
    let keys := o.values.face.keywords
    !keys.contains .shroud && (!keys.contains .hexproof || controller == o.values.controller)

def TargetContext.controllerOf (ctx : TargetContext α) (self : StackId) : Option Player :=
  ((ctx.lookup self).map StackObject.controller).orElse (fun _ => ctx.proposedController)

/-- CR 702.16b, 608.2b. An ability's source supplies its qualities even
after it has left the zone. The ability still supplies its own controller. -/
def TargetContext.sourceOf (ctx : TargetContext α) (self : StackId) : Option (Object α) :=
  (ctx.lookup self).bind (fun
    | .spell o => some o
    | .ability e => ctx.board.lookup e.ability.source <|> e.ability.lastKnown.lookup e.ability.source) <|>
    ctx.proposedSource

private def TargetContext.protectsFrom (ctx : TargetContext α) (self : StackId) (target : Target) : Bool :=
  let forbids := fun (quality : ProtectionQuality) => quality.matches (ctx.sourceOf self) (ctx.controllerOf self)
  match target with
  | .player p => (ctx.board.playerProtectionGrants ctx.playerProtections).any (fun rule =>
      rule.player == p && forbids rule.quality)
  | .object r => (ctx.board.lookup r).any fun o => o.protections.any fun (_,q,_) => forbids q
  | .ability _ => false

private def TargetContext.acceptsEnchant (ctx : TargetContext α) (self : StackId) (qs : List EnchantQuality) (t : AttachmentTarget) :=
  (ctx.controllerOf self).any fun actor =>
    let source := match self with | .spell ref => some ref | _ => none
    EnchantQuality.allows qs actor source ctx.board t

/-- CR 115.5. An ability can target its own source, but never itself. -/
private def TargetSlot.fitsDescription (ctx : TargetContext α) (self : StackId) (slot : TargetSlot) (t : Target) : Bool :=
  match slot with
  | .stackObject f => t.stackId?.any fun id => self != id && (ctx.lookup id).any (fun obj => f.matches ctx obj (ctx.controllerOf self))
  | .enchantObject qs => match t with
    | .object r => self != .spell r && ctx.acceptsEnchant self qs (.object r) && (ctx.board.lookup r).any (·.targetableBy (ctx.controllerOf self))
    | _ => false
  | .relativePlayer who => match t with
    | .player p => (ctx.controllerOf self).any fun controller => who.includes controller p
    | _ => false
  | .enchantPlayer qs => match t with | .player p => ctx.acceptsEnchant self qs (.player p) | _ => false
  | .blockingCreature => match t with
    | .object r => self != .spell r && ctx.blockers.contains r && (ctx.board.lookup r).any fun o =>
        o.zone == .battlefield && o.values.face.types.contains .creature && o.targetableBy (ctx.controllerOf self)
    | _ => false
  | .attackingCreature required relative => match t with
    | .object r => self != .spell r && (ctx.attackers.lookup r).any (fun status => required.all (· == status)) &&
        (relative.all fun who => (ctx.controllerOf self).any fun p => (ctx.attackDestinations.lookup r).any fun
          | .player defender => who.includes p defender | _ => false) &&
        (ctx.board.lookup r).any fun o => o.zone == .battlefield && o.values.face.types.contains .creature &&
          o.targetableBy (ctx.controllerOf self)
    | _ => false
  | .object f | .oneObject (.otherObject f) | .controlledObject _ f | .inPrivateZone _ _ f => match t with
    | .object r => self != .spell r && (ctx.board.lookup r).any fun o =>
      let actor := ctx.controllerOf self
      let eligible := match slot with
        | .oneObject (.otherObject _) => (ctx.lookup self).any (·.sourceRef != r)
        | .inPrivateZone zone holders _ => actor.any fun p =>
          [p, p.opponent].any fun holder => holders.includes p holder && o.zone == zone.ofPlayer holder
        | .controlledObject who _ => actor.any (fun p => o.values.controller.any (who.includes p))
        | _ => true
      eligible && f.matches ctx.board o && o.targetableBy actor
    | _ => false
  | .anyDamageTarget => match t with
    | .object r => (ctx.board.lookup r).any (fun o => o.canReceiveDamage && o.targetableBy (ctx.controllerOf self))
    | .player _ => true | _ => false
  | .damagePlayerOr kind => match t with
    | .object r => (ctx.board.lookup r).any fun o =>
      o.canReceiveDamage && o.values.face.types.contains kind && o.targetableBy (ctx.controllerOf self)
    | .player _ => true | _ => false
  | .player => match t with | .player _ => true | _ => false
  | .objectsResult | .objectResult | .divisionResult | .numberResult | .pilesResult | .holdersResult
  | .objectGroup .. | .playerGroup _ | .divided .. => false

def TargetSlot.accepts (ctx : TargetContext α) (self : StackId) (slot : TargetSlot) (t : Target) : Bool :=
  slot.fitsDescription ctx self t && !ctx.protectsFrom self t

private def TargetSlot.minimumCount (slot : TargetSlot) : Nat :=
  (slot.groupRange?.map TargetRange.minimum).getD 1

private def TargetSlot.canVary (slot : TargetSlot) : Bool :=
  slot.groupRange?.any fun r => r.maximum != some r.minimum

/-- Flat legacy announcements determine a lone variable count by subtraction.
With several variable declarations the minimum and maximum totals also have
unique splits. Every other split can be announced explicitly. -/
private def inferTargetCount? (range : TargetRange) (rest : List TargetSlot) (total : Nat) : Option Nat := do
  if range.maximum == some range.minimum then return range.minimum
  let minimum := (rest.map TargetSlot.minimumCount).sum
  guard (minimum + range.minimum ≤ total)
  if !rest.any TargetSlot.canVary || total == minimum + range.minimum then return total - minimum
  let limit ← range.maximum
  let upper ← rest.mapM fun slot => match slot.groupRange? with | none => some 1 | some r => r.maximum
  guard (total == limit + upper.sum)
  return limit

private def splitTargetSlotsAux (explicitCounts : Bool) : List TargetSlot → List α → List Nat →
    Option (List (TargetSlot × List α))
  | [], ts, counts => if ts.isEmpty && counts.isEmpty then some [] else none
  | .objectsResult :: _, _, _ | .objectResult :: _, _, _ | .divisionResult :: _, _, _
  | .numberResult :: _, _, _ | .pilesResult :: _, _, _ | .holdersResult :: _, _, _ => none
  | slot :: rest, ts, counts => do
    if let some range := slot.groupRange? then
      let (n, remaining) ← match counts with
        | n :: more => some (n, more)
        | [] => if explicitCounts then none else
          (inferTargetCount? range rest ts.length).map (fun n => (n, []))
      guard (range.admits n && n ≤ ts.length)
      return (slot, ts.take n) :: (← splitTargetSlotsAux explicitCounts rest (ts.drop n) remaining)
    let target :: more := ts | none
    return (slot,[target]) :: (← splitTargetSlotsAux explicitCounts rest more counts)

/-- Split the announced targets by occurrence of the word “target”. Counts
are supplied for every group, in declaration order, when explicit. The same
split applies to the original targets, their copy and their replacements. -/
def splitTargetSlots (slots : List TargetSlot) (ts : List α) (counts : List Nat := []) :=
  splitTargetSlotsAux (!counts.isEmpty) slots ts counts

def bindTargetSlots (slots : List TargetSlot) (ts : List Target) (counts : List Nat := []) :
    Option (List (TargetSlot × List Target)) :=
  (splitTargetSlots slots ts counts).filter fun groups =>
    groups.all fun (_,members) => decide members.Nodup

theorem bindTargetSlots_group_distinct (slots : List TargetSlot) (ts : List Target) (counts : List Nat)
    (bound : bindTargetSlots slots ts counts = some groups) (member : (slot, members) ∈ groups) :
    members.Nodup := by
  have valid := (Option.filter_eq_some_iff.mp bound).2
  exact of_decide_eq_true (List.all_eq_true.mp valid _ member)

/-- Index cross-slot restrictions after concatenating multiple spell bodies.
Reading each body separately keeps its local target binder indices meaningful. -/
structure TargetSchema where
  slots : List TargetSlot
  distinct : List (Nat × Nat) := []
  deriving DecidableEq, Repr

private def TargetSchema.appendBody (schema : TargetSchema) (body : AbilityBody) : TargetSchema :=
  let offset := schema.slots.length
  let pairs := body.distinctSlots.map fun (i,j) => (offset + i.val, offset + j.val)
  ⟨schema.slots ++ body.targetSlots, schema.distinct ++ pairs⟩

def TargetSchema.ofBodies (bodies : List AbilityBody) : TargetSchema :=
  bodies.foldl appendBody ⟨[], []⟩

theorem TargetSchema.ofBodies_slots (bodies : List AbilityBody) :
    (ofBodies bodies).slots = bodies.flatMap AbilityBody.targetSlots := by
  suffices ∀ start, (bodies.foldl appendBody start).slots = start.slots ++ bodies.flatMap AbilityBody.targetSlots by
    exact this ⟨[], []⟩
  induction bodies with
  | nil => simp
  | cons body rest ih => simp [ih, appendBody, List.append_assoc]

/-- CR 115.8, 700.2c/d. Each selected occurrence contributes exactly its
printed target declarations, including repeated modes and empty target lists. -/
theorem AbilityProgram.chosen_target_slots (m : ModalAbility) (indices : List Nat)
    (bodies : List AbilityBody) (selected : (AbilityProgram.chosenModes m indices).bodies? = some bodies) :
    (TargetSchema.ofBodies bodies).slots = (printedModeOrder indices).flatMap fun i =>
      (m.options[i]?.map (fun mode => mode.body.targetSlots)).getD [] := by
  rw [TargetSchema.ofBodies_slots]
  by_cases valid : m.Valid indices
  · simp [AbilityProgram.bodies?, ModalAbility.select?, valid] at selected
    subst bodies
    generalize printedModeOrder indices = order
    induction order with
    | nil => rfl
    | cons i rest ih =>
      cases option : m.options[i]? <;> simp [option, ih]
  · simp [AbilityProgram.bodies?, ModalAbility.select?, valid] at selected

def TargetSchema.bind (schema : TargetSchema) (choices : List Target) (counts : List Nat := []) : Option (List (TargetSlot × List Target)) := do
  let groups ← bindTargetSlots schema.slots choices counts
  guard (schema.distinct.all fun (i,j) => groups[i]?.any fun (_, left) =>
    groups[j]?.any fun (_, right) => left.all (!right.contains ·))
  return groups

/-- CR 601.2c. Record the actual number chosen for each group, including
zero, even when the lengths were unambiguous from the flat announcement. -/
def TargetSchema.checkedCounts? (schema : TargetSchema) (ctx : TargetContext α) (self : StackId)
    (choices : List Target) (counts : List Nat := []) : Option (List Nat) := do
  let groups ← schema.bind choices counts
  guard (groups.all fun (slot, ts) => ts.all (slot.memberSlot.accepts ctx self))
  return groups.filterMap fun (slot, ts) => slot.groupRange?.map fun _ => ts.length

def TargetSchema.accepts (schema : TargetSchema) (ctx : TargetContext α) (self : StackId)
    (choices : List Target) (counts : List Nat := []) : Bool :=
  (schema.checkedCounts? ctx self choices counts).isSome

def targetsFitSlots (ctx : TargetContext α) (self : StackId) (slots : List TargetSlot)
    (chosen : List Target) (counts : List Nat := []) : Bool :=
  (TargetSchema.mk slots []).accepts ctx self chosen counts

def AbilityBody.bindTargets (bodies : List AbilityBody) (choices : List Target) (counts : List Nat := []) :=
  (TargetSchema.ofBodies bodies).bind choices counts

/-- The announced choices on a stack object, grouped by their declarations. -/
def StackObject.targetGroups [DecidableEq α] (book : Rulebook α) (origin : StackObject α) :=
  AbilityBody.bindTargets (origin.bodies book) origin.targets origin.targetCounts

/-- Targets available in this game, including stack abilities whose source has left its zone. -/
def TargetContext.candidates (ctx : TargetContext α) : List Target :=
  [.player .one, .player .two] ++ ctx.board.map (.object ∘ Object.ref) ++ ctx.abilities.map (fun e => .ability e.ability.id)

/-- Search the Cartesian product one occurrence at a time. -/
def anyTargetAssignment : List (List Target) → (List Target → Bool) → Bool
  | [], accept => accept []
  | domain :: rest, accept => domain.any fun t => anyTargetAssignment rest (fun ts => accept (t :: ts))

/-- Specification of choosing one member from each occurrence's finite domain. -/
def WithinTargetDomains : List (List Target) → List Target → Prop
  | [], [] => True
  | domain :: rest, t :: ts => t ∈ domain ∧ WithinTargetDomains rest ts
  | _, _ => False

instance decidableWithinTargetDomains : (domains : List (List Target)) → (ts : List Target) →
    Decidable (WithinTargetDomains domains ts)
  | [], [] => isTrue trivial
  | [], _ :: _ | _ :: _, [] => isFalse id
  | domain :: rest, t :: ts =>
    letI := decidableWithinTargetDomains rest ts
    inferInstanceAs (Decidable (t ∈ domain ∧ WithinTargetDomains rest ts))

theorem anyTargetAssignment_iff (domains : List (List Target)) (accept : List Target → Bool) :
    anyTargetAssignment domains accept = true ↔
      ∃ ts, WithinTargetDomains domains ts ∧ accept ts = true := by
  induction domains generalizing accept with
  | nil =>
    constructor
    · intro h; exact ⟨[], trivial, h⟩
    · rintro ⟨ts, h, ok⟩
      cases ts with | nil => exact ok | cons => contradiction
  | cons domain rest ih =>
    simp only [anyTargetAssignment, List.any_eq_true, ih]
    constructor
    · rintro ⟨t, mem, ts, members, ok⟩
      exact ⟨t :: ts, ⟨mem, members⟩, ok⟩
    · rintro ⟨ts, members, ok⟩
      cases ts with
      | nil => contradiction
      | cons t ts => exact ⟨t, members.1, ts, members.2, ok⟩

/-- An assignment of minimum size suffices to demonstrate that targets exist.
Additional members can only introduce more restrictions or duplicate targets. -/
def TargetSchema.hasAssignment (schema : TargetSchema) (ctx : TargetContext α) (self : StackId) : Bool := Id.run do
  let mut domains := []
  let mut counts := []
  for slot in schema.slots do
    if let some range := slot.groupRange? then
      if !range.admits range.minimum then return false
      counts := range.minimum :: counts
      if range.minimum == 0 then continue
      let eligible := ctx.candidates.filter (slot.memberSlot.accepts ctx self)
      if eligible.length < range.minimum then return false
      domains := (List.replicate range.minimum eligible) ++ domains
    else
      domains := (ctx.candidates.filter (slot.accepts ctx self)) :: domains
  return anyTargetAssignment domains.reverse (fun ts => schema.accepts ctx self ts counts.reverse)

/-- Existence for a single slot without a prescribed source or controller. -/
def TargetSlot.hasCandidate (ctx : TargetContext α) (slot : TargetSlot) : Bool :=
  let fresh := StackId.ability ((ctx.abilities.map (·.ability.id)).foldl max 0 + 1)
  [Player.one, .two].any fun p =>
    (TargetSchema.mk [slot] []).hasAssignment {ctx with proposedController := some p} fresh

/-- CR 115.6. Requiring target declarations is a property of the text.
Being targeted depends on the choices made for this instance. -/
def StackObject.requiresTargets [DecidableEq α] (book : Rulebook α) (o : StackObject α) : Bool :=
  (o.bodies book).any (!·.targetSlots.isEmpty)

def StackObject.isTargeted (o : StackObject α) : Bool := !o.targets.isEmpty

end Qedh
