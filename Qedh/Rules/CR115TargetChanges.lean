import Qedh.Rules.CR115Targets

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

/-- CR 115.7f. Changing any target list preserves the announced shares on
every spell and on every ability, including the affected stack entry. -/
theorem State.setStackTargets_divisions (s : State α) (id : StackId) (targets : List Target) :
    let changed := s.setStackTargets id targets
    changed.cards.map Card.divisions = s.cards.map Card.divisions ∧
      changed.stackAbilities.map (·.ability.divisions) = s.stackAbilities.map (·.ability.divisions) := by
  cases id with
  | spell r =>
    refine ⟨map_modify_preserved _ _ ?_ _ _, rfl⟩
    intro c
    dsimp
    split <;> try rfl
    cases c.place <;> rfl
  | ability i =>
    refine ⟨rfl, ?_⟩
    simp only [setStackTargets, List.map_map]
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply]
    split <;> rfl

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
def changeStackTargets? [DecidableEq α] (book : Rulebook α) (s : State α) (id : StackId)
    (mode : TargetChange) (targets : List Target) : Option (State α) := do
  let ctx := s.targetContext
  let subject ← ctx.lookup id
  let schema := TargetSchema.ofBodies (← subject.bodies? book)
  let next := s.setStackTargets id targets
  guard (schema.allowsChange ctx next.targetContext id mode subject.targets targets subject.targetCounts)
  return next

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
  let valid := fun proposed => proposed != old && (changeStackTargets? book s subject.id mode proposed).isSome
  if mode == .one then
    return choices.zipIdx.any fun (options,i) => options.any fun t => valid (old.set i t)
  return anyTargetAssignment choices valid

end Qedh
