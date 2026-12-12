import Qedh.Rules.CR115Targets
import Qedh.Rules.CR115TargetEvents

namespace Qedh

/-- Replace just the target list on this stack identity, preserving its position,
controller, ability body, and source generation. -/
def State.setStackTargets (s : State α) (id : StackId) (targets : List Target) : State α :=
  match id with
  | .spell ref => s.edit ref fun c => match c.place with
    | .stack p _ => {c with place := .stack p targets}
    | _ => c
  | .ability id => {s with stackAbilities := s.stackAbilities.map fun e =>
      if e.ability.id == id then {e with targets} else e}

private theorem map_modify_preserved (f : α → β) (g : α → α) (keep : ∀ a, f (g a) = f a)
    (xs : List α) (i : Nat) : (xs.modify i g).map f = xs.map f := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih => cases i <;> simp [keep, ih]

private theorem State.setStackTargets_preserves (s : State α) (id : StackId) (targets : List Target)
    (cardField : Card α → β) (abilityField : AbilityInstance α → γ)
    (keep : ∀ c p, cardField {c with place := .stack p targets} = cardField c) :
    let changed := s.setStackTargets id targets
    changed.cards.map cardField = s.cards.map cardField ∧
      changed.stackAbilities.map (fun e => abilityField e.ability) = s.stackAbilities.map (fun e => abilityField e.ability) := by
  cases id with
  | spell r =>
    refine ⟨map_modify_preserved _ _ ?_ _ _, rfl⟩
    intro c
    dsimp
    split <;> try rfl
    cases c.place <;> first | rfl | apply keep
  | ability i =>
    refine ⟨rfl, ?_⟩
    simp only [setStackTargets, List.map_map]
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply]
    split <;> rfl

/-- CR 115.7f. Changing any target list preserves the announced shares on
every spell and on every ability, including the affected stack entry. -/
theorem State.setStackTargets_divisions (s : State α) (id : StackId) (targets : List Target) :
    let changed := s.setStackTargets id targets
    changed.cards.map Card.divisions = s.cards.map Card.divisions ∧
      changed.stackAbilities.map (·.ability.divisions) = s.stackAbilities.map (·.ability.divisions) :=
  s.setStackTargets_preserves id targets _ _ (by intros; rfl)

/-- CR 115.8 and 700.2f. Reassigning targets preserves all spell mode
selections and all activated and triggered ability programs on the stack. -/
theorem State.setStackTargets_modes (s : State α) (id : StackId) (targets : List Target) :
    let changed := s.setStackTargets id targets
    changed.cards.map Card.chosenModes = s.cards.map Card.chosenModes ∧
      changed.stackAbilities.map (·.ability.program) = s.stackAbilities.map (·.ability.program) :=
  s.setStackTargets_preserves id targets _ _ (by intros; rfl)

def TargetChange.permits (mode : TargetChange) (old proposed : List Target) : Bool :=
  let count := ((old.zip proposed).filter fun (a,b) => a != b).length
  old.length == proposed.length && match mode with
    | .all => count == old.length
    | .one => count == 1
    | .any | .chooseNew => true

/-- CR 115.7a–e. Check changes simultaneously on the proposed final stack.
An unchanged target which was already illegal may remain illegal. -/
def TargetSchema.allowsChange (schema : TargetSchema) (before after : TargetContext α) (self : StackId)
    (mode : TargetChange) (old proposed : List Target) (counts : List Nat := []) : Bool :=
  mode.permits old proposed && (schema.bind proposed counts).any fun groups =>
    let members := groups.flatMap fun (slot, ts) => ts.map fun t => (slot.memberSlot, t)
    (old.zip members).all fun (t, slot, u) => slot.accepts after self u ||
      (t == u && !slot.accepts before self t)

/-- Apply a concrete target reassignment to an existing spell or ability. -/
private def checkedTargetChange? [DecidableEq α] (book : Rulebook α) (s : State α) (id : StackId)
    (mode : TargetChange) (targets : List Target) : Option (StackObject α × State α) := do
  let ctx := s.targetContext
  let subject ← ctx.lookup id
  let schema := TargetSchema.ofBodies (← subject.bodies? book)
  let next := s.setStackTargets id targets
  guard (schema.allowsChange ctx next.targetContext id mode subject.targets targets subject.targetCounts)
  return (subject, next)

def changeStackTargets? [DecidableEq α] (book : Rulebook α) (s : State α) (id : StackId)
    (mode : TargetChange) (targets : List Target) : Option (State α) := do
  let (old, next) ← checkedTargetChange? book s id mode targets
  return recordTargetAcquisitions book next {old.spellOrAbilityInfo with targets} old.targets

theorem changeStackTargets_preserves_modes [DecidableEq α] (book : Rulebook α) (s after : State α)
    (id : StackId) (mode : TargetChange) (targets : List Target)
    (accepted : changeStackTargets? book s id mode targets = some after) :
    after.cards.map Card.chosenModes = s.cards.map Card.chosenModes ∧
      after.stackAbilities.map (·.ability.program) = s.stackAbilities.map (·.ability.program) := by
  obtain ⟨⟨old, next⟩, h, placed⟩ := Option.bind_eq_some_iff.mp accepted
  have placed : recordTargetAcquisitions book next {old.spellOrAbilityInfo with targets} old.targets = after :=
    Option.some.inj placed
  subst after
  have unchanged := recordTargetAcquisitions_preserves_stack book next
    {old.spellOrAbilityInfo with targets} old.targets
  have nextEq : next = s.setStackTargets id targets := by
    cases found : s.targetContext.lookup id with
    | none => simp [checkedTargetChange?, found] at h
    | some subject =>
      cases text : subject.bodies? book with
      | none => simp [checkedTargetChange?, found, text] at h
      | some bodies =>
        simp [checkedTargetChange?, found, text, guard] at h
        split at h
        · exact (congrArg Prod.snd (Option.some.inj h)).symm
        · cases h
  rw [unchanged.1, unchanged.2, nextEq]
  exact s.setStackTargets_modes id targets

/-- A mandatory change cannot stall resolution when no legal replacement
exists. Include a vanished original among the candidates for an unchanged slot. -/
def hasTargetChange [DecidableEq α] (book : Rulebook α) (s : State α) (subject : StackObject α)
    (mode : TargetChange) : Bool := Id.run do
  let old := subject.targets
  if old.isEmpty then return false
  let schema := TargetSchema.ofBodies (subject.bodies book)
  let some groups := schema.bind old subject.targetCounts | return false
  let ctx := s.targetContext
  -- Stack filters can inspect the subject's final targets. Such candidates
  -- must be checked against the complete reassignment.
  let choices := groups.flatMap fun (slot, ts) =>
    let possible := match slot.memberSlot with
      | .stackObject _ => ctx.candidates.filter fun t => t.stackId?.any (fun id => id != subject.id && (ctx.lookup id).isSome)
      | member => ctx.candidates.filter (member.accepts ctx subject.id)
    ts.map fun t => if mode == .all then possible.filter (· != t) else (t :: possible).eraseDups
  let valid := fun proposed => proposed != old && (checkedTargetChange? book s subject.id mode proposed).isSome
  if mode == .one then
    return choices.zipIdx.any fun (options,i) => options.any fun t => valid (old.set i t)
  return anyTargetAssignment choices valid

end Qedh
