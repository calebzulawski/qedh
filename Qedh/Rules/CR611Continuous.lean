import Qedh.Rules.CR704World

namespace Qedh

/-- A singleton keeps its direct object reference in saved states. -/
def ObjectFilter.fixedRecipients : List Ref → ObjectFilter
  | [r] => .ref r
  | rs => .refs rs

theorem ObjectFilter.matches_fixedRecipients (rs : List Ref) (b : Board α) (o : Object α) :
    (ObjectFilter.fixedRecipients rs).matches b o = rs.contains o.ref := by
  match rs with
  | [] => rfl
  | [r] => simp [fixedRecipients,ObjectFilter.matches,Bool.beq_eq_decide_eq,eq_comm]
  | _ :: _ :: _ => rfl

/-- CR 611.2c, 613.6. Each layer gets one indivisible part of the resolving
effect, carrying the same original identities, duration, source and timestamp. -/
def Effect.fromResolution (origin : StackObject α) (refs : List Ref) (time : Nat) (duration : Duration)
    (parts : List (Layer × Modification α)) : List (Effect α) :=
  if refs.isEmpty then [] else
    (parts.map Prod.fst).eraseDups.filterMap fun l => do
      let first :: rest := parts.filterMap (fun (k,op) => if k == l then some op else none) | none
      return {layer := l, timestamp := time, selector := .fixedRecipients refs, change := first,
              additional := rest, duration, resolvedFrom := some origin}

theorem Effect.fromResolution_shared (origin : StackObject α) (refs : List Ref) (time : Nat) (d : Duration)
    (parts : List (Layer × Modification α)) {e : Effect α}
    (h : e ∈ Effect.fromResolution origin refs time d parts) :
    e.selector = .fixedRecipients refs ∧ e.timestamp = time ∧
      e.duration = d ∧ e.resolvedFrom = some origin := by
  unfold fromResolution at h
  split at h
  · simp at h
  obtain ⟨l,_,he⟩ := List.mem_filterMap.mp h
  dsimp only at he
  split at he
  · cases Option.some.inj he
    exact ⟨rfl,rfl,rfl,rfl⟩
  · contradiction

def ResolvingChange.components (changes : List (ResolvingChange ν)) (value : ν → Int) (p : Player) :
    List (Layer × Modification α) :=
  changes.map fun c => (c.evaluate value).component p

/-- CR 611.2d. Every component stored in a layer contains exactly the operands
evaluated on resolution, in printed order. Subsequent boards play no part in them. -/
theorem Effect.fromResolution_fixes_values (origin : StackObject α) (refs : List Ref) (time : Nat) (d : Duration)
    (changes : List (ResolvingChange ν)) (value : ν → Int) {e : Effect α}
    (created : e ∈ Effect.fromResolution origin refs time d (ResolvingChange.components changes value origin.controller)) :
    e.change :: e.additional = (ResolvingChange.components (α := α) changes value origin.controller).filterMap
      (fun (l,c) => if l == e.layer then some c else none) := by
  unfold fromResolution at created
  split at created
  · simp at created
  obtain ⟨layer,_,he⟩ := List.mem_filterMap.mp created
  dsimp only at he
  split at he
  · cases Option.some.inj he
    simp_all
  · contradiction

def addContinuousGroups (s : State α) (origin : StackObject α) (duration : Duration)
    (groups : List (List Ref × List (Layer × Modification α))) : State α :=
  let stamp := s.nextEffectTimestamp
  let bound := duration.bindTurn s.turn
  let effects := groups.flatMap fun (refs, parts) => Effect.fromResolution origin refs stamp bound parts
  {s with effects := s.effects ++ effects}

def applyContinuousGroups (s : State α) (origin : StackObject α) (duration : Duration)
    (groups : List (List Ref × List (Layer × Modification α))) : State α :=
  if !duration.canBegin s origin then s else s.observeTransition (addContinuousGroups s origin duration groups)

def applyContinuous (s : State α) (origin : StackObject α) (refs : List Ref)
    (parts : List (Layer × Modification α)) (duration : Duration) : State α :=
  applyContinuousGroups s origin duration [(refs, parts)]

end Qedh
