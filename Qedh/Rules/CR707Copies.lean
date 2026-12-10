import Qedh.Rules.CR115TargetChanges
import Qedh.Rules.CR111Tokens

namespace Qedh

/-- CR 111.5, 111.12, 707.2. The creating instruction can only copy a live
object through this reference. An instruction using last known information can
instead supply its captured face directly to createTokenFaces. -/
def createTokenCopies [DecidableEq α] (book : Rulebook α) (s : State α) (players : List Player)
    (original : Ref) (count : Nat) (origin : Option (StackObject α) := none) : State α :=
  match s.copiableFace? original with
  | some face => createTokenFaces book s players face count origin
  | none => s

/-- CR 112.2a, 707.12. The copy first exists in the source card's zone.
Its owner may differ from that zone's owner. Actual zone moves still use CR 400.3. -/
def createCardCopyToCast? (s : State α) (original : Ref) (caster : Player) : Option (State α × Ref) := do
  let o ← s.board.lookup original
  guard (o.card.kind == .card)
  let place ← match o.zone with
    | .library p => some (.copyOrigin .library p)
    | .hand p => some (.copyOrigin .hand p)
    | .graveyard p => some (.copyOrigin .graveyard p)
    | .exile => some .exile
    | .command => some .command
    | .ante => some .ante
    | .stack | .battlefield => none
  let face ← s.copiableFace? original
  let copy : Card α := { printed := face, owner := caster, place, kind := .cardCopy }
  let next := s.makeRoomAtTop o.zone
  return ({next with cards := next.cards ++ [copy]}, ⟨s.cards.length, 0⟩)

/-- CR 707.10c. The choice is made before the copy joins the stack. -/
def newTargetsOK (ctx : TargetContext α) (self : StackId) (slots : List TargetSlot)
    (old chosen : List Target) (counts : List Nat := []) : Bool :=
  (TargetSchema.mk slots []).allowsChange ctx ctx self .chooseNew old chosen counts

def State.putSpellCopy (s : State α) (face : Face α) (controller : Player) (chosen : List Target)
    (choice : Option CastingChoice := none) (declared : Option CostDeclaration := none) (x := 0) (modes : ModeChoices := []) (targetCounts : List Nat := []) (divisions : List TargetDivision := []) : State α :=
  let raised := s.makeRoomAtTop .stack
  let copy : Card α := {printed := face, owner := controller, place := .stack controller chosen, kind := .spellCopy,
                        castingChoice := choice, declaredCost := declared, announcedX := x, chosenModes := modes, targetCounts, divisions}
  {raised with cards := raised.cards ++ [copy]}

theorem State.putSpellCopy_object (s : State α) (face : Face α) (p : Player) (ts : List Target) :
    (s.putSpellCopy face p ts).cards.getLast? =
      some {printed := face, owner := p, place := .stack p ts, kind := .spellCopy} := by
  simp [State.putSpellCopy]

theorem State.putSpellCopy_modes (s : State α) (face : Face α) (p : Player) (ts : List Target)
    (choice : Option CastingChoice) (declared : Option CostDeclaration) (x : Nat) (modes : ModeChoices) :
    ((s.putSpellCopy face p ts choice declared x modes).cards.getLast?).map Card.chosenModes = some modes := by
  simp [State.putSpellCopy]

theorem State.putSpellCopy_targetCounts (s : State α) (face : Face α) (p : Player) (ts : List Target)
    (choice : Option CastingChoice) (declared : Option CostDeclaration) (x : Nat) (modes : ModeChoices) (counts : List Nat) :
    ((s.putSpellCopy face p ts choice declared x modes counts).cards.getLast?).map Card.targetCounts = some counts := by
  simp [State.putSpellCopy]

theorem State.putSpellCopy_divisions (s : State α) (face : Face α) (p : Player) (ts : List Target)
    (choice : Option CastingChoice) (declared : Option CostDeclaration) (x : Nat) (modes : ModeChoices)
    (counts : List Nat) (shares : List TargetDivision) :
    ((s.putSpellCopy face p ts choice declared x modes counts shares).cards.getLast?).map Card.divisions = some shares := by
  simp [State.putSpellCopy]

/-- CR 112.1a, 112.2, 707.10. Put an independent spell on top of the stack
with frozen copiable characteristics. Its owner is the player who receives it.
The copying effect neither casts it nor pays its mana cost. -/
def copyStackSpell? [DecidableEq α] (book : Rulebook α) (s : State α) (original : Ref)
    (controller : Player) (newTargets : Option (List Target) := none) : Option (State α) := do
  let o ← s.board.lookup original
  let .stack _ old := o.card.place | none
  guard (!o.protectsSpell book .copySelf)
  let face ← s.copiableFace? original
  let ref := Ref.mk s.cards.length 0
  let selected ← face.selectedSpell? book ref o.card.chosenModes
  let chosen := newTargets.getD old
  let copied := s.putSpellCopy face controller chosen o.card.castingChoice o.card.declaredCost o.card.announcedX o.card.chosenModes o.card.targetCounts o.card.divisions
  let copied := copied.setPaymentObjects ref (s.paymentObjects original)
  if newTargets.isSome && chosen != old then
    let spell ← copied.board.lookup ref
    let schema := TargetSchema.ofBodies (← spell.selectedSpell? book).bodies
    let ctx := {s.targetContext with proposedController := some controller}
    guard (schema.allowsChange ctx ctx (.spell ref) .chooseNew old chosen o.card.targetCounts)
  return copied.watchDurations (fun _ => copied.board) (.spell ref) ref controller selected.bodies

/-- After the optional target change, the new ability has its own identity
and controller. Its program includes the original announcement of every mode. -/
def State.putAbilityCopy (s : State α) (original : AbilityInstance α) (p : Player) (targets : List Target) : State α :=
  let copy := {original with id := s.nextAbilityId, controller := p}
  let next := {(s.pushAbility copy targets) with nextAbilityId := s.nextAbilityId + 1}
  next.watchAbility s.board copy

theorem State.putAbilityCopy_program (s : State α) (a : AbilityInstance α) (p : Player) (ts : List Target) :
    ((s.putAbilityCopy a p ts).stackAbilities.head?).map (·.ability.program) = some a.program := by
  simp only [putAbilityCopy, State.watchAbility, State.watchDurations]
  split <;> rfl

/-- CR 707.10. A copied activation keeps its own cost announcement, and a
copied trigger keeps the value bound when that instance was created. -/
theorem State.putAbilityCopy_preserves_X (s : State α) (a : AbilityInstance α) (p : Player) (ts : List Target) :
    ((s.putAbilityCopy a p ts).stackAbilities.head?).map (·.ability.announcedX) = some a.announcedX := by
  simp only [putAbilityCopy, State.watchAbility, State.watchDurations]
  split <;> rfl

/-- CR 707.10/10b. Copy the captured stack ability, including its source and
last known information. No paid cost or triggering event is repeated. -/
def copyStackObject? [DecidableEq α] (book : Rulebook α) (s : State α) (original : StackId)
    (controller : Player) (newTargets : Option (List Target) := none) : Option (State α) := do
  match original with
  | .spell r => copyStackSpell? book s r controller newTargets
  | .ability id =>
    let some (.ability entry) := s.targetContext.lookup (.ability id) | none
    let bodies ← entry.ability.program.bodies?
    let instanceId := s.nextAbilityId
    let chosen := newTargets.getD entry.targets
    if chosen != entry.targets then
      let ctx := {s.targetContext with proposedController := some controller}
      let schema := TargetSchema.ofBodies bodies
      guard (schema.allowsChange ctx ctx (.ability instanceId) .chooseNew entry.targets chosen entry.ability.targetCounts)
    return s.putAbilityCopy entry.ability controller chosen

/-- When new targets are optional the original is still on the stack during
selection. The new object receives its own identity after the choice. -/
def copyOrChooseTargets [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (id : StackId) (mayChoose : Bool) : State α := Id.run do
  let some original := s.targetContext.lookup id | return s
  if let .spell spell := original then
    if spell.protectsSpell book .copySelf then return s
  if mayChoose && !original.targets.isEmpty then
    let question := match id with
      | .spell r => ResolutionQuestion.copyTargets r original.targets
      | .ability i => .copyAbilityTargets i original.targets
    return {s with resolutionPrompt := some ⟨origin.controller, question, origin, []⟩}
  return (copyStackObject? book s id origin.controller).getD s

end Qedh
