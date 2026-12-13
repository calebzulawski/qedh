import Qedh.Rules.CR115TargetChanges
import Qedh.Rules.CR111Tokens

namespace Qedh

/-- CR 111.5, 111.12, 707.2. The creating instruction can only copy a live
object through this reference. An instruction using last known information can
instead supply its captured face directly to createTokenFaces. -/
def createTokenCopies [DecidableEq α] (book : Rulebook α) (s : State α) (players : List Player)
    (original : Ref) (count : Nat) (origin : Option (StackObject α) := none) : State α :=
  match s.copiableValues? original with
  | some values =>
    let face := values.room.elim values.face RoomFaces.lockedFace
    createTokenFaces book s players face count origin (room := values.room) (inset := values.inset)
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
  let values ← s.copiableValues? original
  let face := if o.card.splitRight.isSome then o.card.printed else values.face
  let copy : Card α := {
    printed := face, splitRight := o.card.splitRight, inset := values.inset, owner := caster, place, kind := .cardCopy}
  let next := s.makeRoomAtTop o.zone
  return ({next with cards := next.cards ++ [copy]}, ⟨s.cards.length, 0⟩)

/-- CR 707.10c. The choice is made before the copy joins the stack. -/
def newTargetsOK (ctx : TargetContext α) (self : StackId) (slots : List TargetSlot)
    (old chosen : List Target) (counts : List Nat := []) : Bool :=
  (TargetSchema.mk slots []).allowsChange ctx ctx self .chooseNew old chosen counts

def State.putSpellCopy (s : State α) (face : Face α) (controller : Player) (chosen : List Target)
    (choice : Option CastingChoice := none) (declared : Option CostDeclaration := none) (x := 0)
    (modes : ModeChoices := []) (targetCounts : List Nat := []) (divisions : List TargetDivision := [])
    (halves : Option SplitChoice := none) (room : Option (RoomFaces α) := none)
    (inset : Option (InsetFace α) := none) (castInset : Option InsetKind := none)
    (splices : List (SplicedText α) := []) : State α :=
  let raised := s.makeRoomAtTop .stack
  let copy : Card α := {printed := face, owner := controller, place := .stack controller chosen, kind := .spellCopy,
                        castingChoice := choice, declaredCost := declared, announcedX := x, chosenModes := modes,
                        targetCounts, divisions, splitCast := halves, inset, castInset, splices}
  {raised with cards := raised.cards ++ [room.elim copy (·.install copy)]}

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

def SpellCopySource.targets (original : SpellCopySource α) : List Target :=
  (StackObject.spell original.spell).targets

private def SpellCopySource.put (original : SpellCopySource α) (s : State α)
    (controller : Player) (targets : List Target) : State α :=
  let c := original.spell.card
  let inset := if c.castInset.isSome then none else original.inset
  let placed := s.putSpellCopy original.face controller targets c.castingChoice c.declaredCost
    c.announcedX c.chosenModes c.targetCounts c.divisions c.splitCast original.room inset c.castInset c.splices
  placed.setPaymentObjects ⟨s.cards.length, 0⟩ original.payments

/-- CR 707.10c. Validate each assignment against the original stack
before any members of a batch appear there. -/
def SpellCopySource.allowsTargets [DecidableEq α] (book : Rulebook α) (original : SpellCopySource α)
    (s : State α) (controller : Player) (chosen : List Target) : Bool := Id.run do
  if chosen == original.targets then return true
  let id := Ref.mk s.cards.length 0
  let proposed := original.put s controller chosen
  let some copy := proposed.board.lookup id | return false
  let some selected := copy.selectedSpell? book | return false
  let ctx := {s.targetContext with proposedController := some controller, proposedSource := some copy}
  return (TargetSchema.ofBodies selected.bodies).allowsChange ctx ctx (.spell id) .chooseNew
    original.targets chosen original.spell.card.targetCounts

/-- CR 405.3, 707.10. Put the prevalidated assignments on the stack in
the controller's chosen order, then observe the complete batch. -/
def SpellCopySource.placeBatch? [DecidableEq α] (book : Rulebook α) (original : SpellCopySource α)
    (s : State α) (controller : Player) (assignments : List (List Target)) : Option (State α) := do
  guard (!original.spell.protectsSpell book .copySelf)
  guard (assignments.all (original.allowsTargets book s controller))
  let c := original.spell.card
  let first := s.cards.length
  let face := {original.face with abilities := original.face.abilities ++ c.spliceAbilities}
  let selected ← face.selectedSpell? book ⟨first, 0⟩ c.chosenModes c.spellAdditions
  let copies := assignments.foldl (fun st targets => original.put st controller targets) s
  let refs := (List.range assignments.length).map fun offset => Ref.mk (first + offset) 0
  let board := copies.board
  let watching := refs.foldl (fun st r =>
    st.watchDurations (fun _ => board) (.spell r) r controller selected.bodies) copies
  let ctx : TargetContext α := {board, abilities := watching.stackAbilities}
  let observes := watching.mayObserveTargeting book
  let events := (refs.zip assignments).flatMap fun (r, targets) =>
    if targets.isEmpty || !observes then [.spellCopied controller r] else
      let targeting := (ctx.lookup (.spell r)).toList.flatMap fun item =>
        item.spellOrAbilityInfo.targetAcquisitions ctx
      targeting ++ [.spellCopied controller r]
  return recordEventBatchOn book board watching events

/-- A targeted copying instruction requires a live source spell. -/
def copyStackSpell? [DecidableEq α] (book : Rulebook α) (s : State α) (original : Ref)
    (controller : Player) (newTargets : Option (List Target) := none) : Option (State α) := do
  let source ← s.spellCopySource? original
  source.placeBatch? book s controller [newTargets.getD source.targets]

/-- Triggered instructions referring to the spell that caused their own
occurrence can use the copiable values recorded immediately before it left. -/
def StackedAbility.triggeringSpellCopy? (entry : StackedAbility α) (s : State α) :
    Option (SpellCopySource α) := do
  let r ← entry.ability.origin.triggeringSpell?
  let departure := (s.stackAbilities.find? (·.ability.id == entry.ability.id)).bind (·.ability.departedSpell)
  s.spellCopySource? r <|> (departure <|> entry.ability.departedSpell).filter (·.spell.ref == r)

def SpellCopySource.copyOrChooseTargets [DecidableEq α] (book : Rulebook α) (s : State α)
    (origin : StackObject α) (original : SpellCopySource α) (count : Nat) (mayChoose : Bool) : State α :=
  if count == 0 || original.spell.protectsSpell book .copySelf then s
  else if mayChoose && !original.targets.isEmpty then
    {s with resolutionPrompt := some ⟨origin.controller,
      .copyTargets original.spell.ref original.targets (some ⟨original, count, []⟩), origin, []⟩}
  else (original.placeBatch? book s origin.controller (List.replicate count original.targets)).getD s

/-- After the optional target change, the new ability has its own identity
and controller. Its program includes the original announcement of every mode. -/
def State.putAbilityCopy (s : State α) (original : AbilityInstance α) (p : Player) (targets : List Target) : State α :=
  let stamp := if original.delayed.isSome then original.sourceFaceChanges else s.faceChangeCount original.source
  let copy := {original with id := s.nextAbilityId, controller := p, copied := true, sourceFaceChanges := stamp}
  let next := {(s.pushAbility copy targets) with nextAbilityId := s.nextAbilityId + 1}
  next.watchAbility s.board copy

theorem State.putAbilityCopy_program (s : State α) (a : AbilityInstance α) (p : Player) (ts : List Target) :
    ((s.putAbilityCopy a p ts).stackAbilities.head?).map (·.ability.program) = some a.program := by
  simp only [putAbilityCopy, State.watchAbility_stackAbilities]
  rfl

/-- CR 707.10. A copied activation keeps its own cost announcement, and a
copied trigger keeps the value bound when that instance was created. -/
theorem State.putAbilityCopy_preserves_X (s : State α) (a : AbilityInstance α) (p : Player) (ts : List Target) :
    ((s.putAbilityCopy a p ts).stackAbilities.head?).map (·.ability.announcedX) = some a.announcedX := by
  simp only [putAbilityCopy, State.watchAbility_stackAbilities]
  rfl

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
      let ctx := {s.targetContext with
        proposedController := some controller
        proposedSource := s.board.lookup entry.ability.source <|> entry.ability.lastKnown.lookup entry.ability.source}
      let schema := TargetSchema.ofBodies bodies
      guard (schema.allowsChange ctx ctx (.ability instanceId) .chooseNew entry.targets chosen entry.ability.targetCounts)
    let next := s.putAbilityCopy entry.ability controller chosen
    let some copy := next.stackAbilities.head? | none
    return recordTargetAcquisitions book next (StackObject.ability copy).spellOrAbilityInfo

/-- When new targets are optional the original is still on the stack during
selection. The new object receives its own identity after the choice. -/
def copyOrChooseTargets [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (id : StackId) (mayChoose : Bool) : State α := Id.run do
  match id with
  | .spell r =>
    let some original := s.spellCopySource? r | return s
    return original.copyOrChooseTargets book s origin 1 mayChoose
  | .ability i =>
    let some original := s.targetContext.lookup id | return s
    if mayChoose && !original.targets.isEmpty then
      return {s with resolutionPrompt := some ⟨origin.controller,
        .copyAbilityTargets i original.targets, origin, []⟩}
    return (copyStackObject? book s id origin.controller).getD s

end Qedh
