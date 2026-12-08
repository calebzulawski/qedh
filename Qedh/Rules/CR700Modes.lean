import Qedh.Abilities

namespace Qedh

def ModalAbility.options (m : ModalAbility) : List SpellMode := m.first :: m.second :: m.further

/-- CR 700.2d/i. Validate the announced multiset of printed indices. Each
repetition contributes its full weight. Missing indices cannot supply a mode. -/
def ModalAbility.Valid (m : ModalAbility) (chosen : List Nat) : Prop :=
  (∀ i ∈ chosen, i < m.options.length) ∧
  (m.allowRepeats = true ∨ chosen.Nodup) ∧
  match m.limit with
  | .count lo hi => lo ≤ chosen.length ∧ chosen.length ≤ hi
  | .pawprints n => (∀ i ∈ chosen, 0 < (m.options[i]?.map SpellMode.pawprints).getD 0) ∧
      (chosen.map fun i => (m.options[i]?.map SpellMode.pawprints).getD 0).sum ≤ n

instance (m : ModalAbility) (chosen : List Nat) : Decidable (m.Valid chosen) := by
  unfold ModalAbility.Valid
  split <;> infer_instance

/-- Preserve repetitions while placing the chosen indices in printed order. -/
def printedModeOrder : List Nat → List Nat := orderedBy (· ≤ ·)

/-- CR 608.2c. Bind targets and execute selected modes in printed order,
even when the player announces the indices in a different order. -/
def ModalAbility.select? (m : ModalAbility) (chosen : List Nat) : Option (List (Nat × SpellMode)) :=
  if m.Valid chosen then some ((printedModeOrder chosen).filterMap fun i => m.options[i]?.map (i, ·)) else none

@[simp] theorem ModalAbility.select_iff (m : ModalAbility) (chosen : List Nat) :
    (m.select? chosen).isSome = true ↔ m.Valid chosen := by
  unfold select?
  split <;> simp_all

theorem ModalAbility.selected_indices (m : ModalAbility) (chosen : List Nat) (selected : List (Nat × SpellMode))
    (h : m.select? chosen = some selected) : selected.map Prod.fst = printedModeOrder chosen := by
  unfold select? at h
  split at h
  next valid =>
    injection h with eq
    subst selected
    have sorted := orderedBy_perm (fun a b : Nat => decide (a ≤ b)) chosen
    suffices keep : ∀ xs : List Nat, (∀ i ∈ xs, i < m.options.length) →
        (xs.filterMap (fun i => m.options[i]?.map (i, ·))).map Prod.fst = xs by
      exact keep _ (fun i hi => valid.1 i (sorted.mem_iff.mp hi))
    intro xs
    induction xs with
    | nil => simp
    | cons i is ih =>
      intro bounds
      have hi := bounds i (by simp)
      simp [List.getElem?_eq_getElem hi, ih (fun j hj => bounds j (by simp [hj]))]
  next => contradiction

theorem ModalAbility.selection_perm (m : ModalAbility) (chosen : List Nat) (selected : List (Nat × SpellMode))
    (h : m.select? chosen = some selected) : (selected.map Prod.fst).Perm chosen := by
  rw [m.selected_indices chosen selected h]
  exact orderedBy_perm _ _

theorem ModalAbility.at_least_two (m : ModalAbility) : 2 ≤ m.options.length := by
  simp [options]

theorem ModalAbility.pawprints_iff (m : ModalAbility) (budget : Nat) (limit : m.limit = .pawprints budget)
    (chosen : List Nat) (indices : ∀ i ∈ chosen, i < m.options.length)
    (repeats : m.allowRepeats = true ∨ chosen.Nodup)
    (positive : ∀ i ∈ chosen, 0 < (m.options[i]?.map SpellMode.pawprints).getD 0) :
    (m.select? chosen).isSome = true ↔
      (chosen.map fun i => (m.options[i]?.map SpellMode.pawprints).getD 0).sum ≤ budget := by
  rw [select_iff]
  unfold Valid
  rw [limit]
  exact ⟨fun h => h.2.2.2, fun h => ⟨indices,repeats,positive,h⟩⟩

/-- Enumerate each multiset in printed order. Positive costs bound the number of
occurrences in a pawprint budget. The legalizer checks the resulting targets. -/
def ModalAbility.selections (m : ModalAbility) : List (List Nat) :=
  let bound := match m.limit with | .count _ hi => hi | .pawprints n => n
  let rec groups : List Nat → Nat → List (List Nat)
    | [], _ => [[]]
    | i :: rest, room =>
      let maxCopies := if m.allowRepeats then room else min 1 room
      (List.range (maxCopies + 1)).flatMap fun n =>
        (groups rest (room - n)).map (List.replicate n i ++ ·)
  (groups (List.range m.options.length) bound).filter (fun xs => decide (m.Valid xs))

/-- The text captured from a source survives its departure. A trigger captures
its options before its controller chooses. A copy inherits the chosen program. -/
inductive AbilityProgram
  | fixed (body : AbilityBody)
  | awaitingModes (definition : ModalAbility)
  | chosenModes (definition : ModalAbility) (indices : List Nat)
  deriving DecidableEq, Repr

def AbilityProgram.bodies? : AbilityProgram → Option (List AbilityBody)
  | .fixed body => some [body]
  | .awaitingModes _ => none
  | .chosenModes definition indices => do
    return (← definition.select? indices).map (·.2.body)

/-- Before the choice, keep the information any still-possible mode could read. -/
def AbilityProgram.possibleBodies (program : AbilityProgram) : List AbilityBody :=
  match program with
  | .awaitingModes m => m.options.map SpellMode.body
  | _ => program.bodies?.getD []

def AbilityProgram.announce? : AbilityProgram → Option (List Nat) → Option AbilityProgram
  | .fixed b, none => some (.fixed b)
  | .awaitingModes m, some indices =>
    if m.Valid indices then some (.chosenModes m (printedModeOrder indices)) else none
  | _, _ => none

theorem AbilityProgram.announce_modal_iff (m : ModalAbility) (indices : List Nat) :
    ((AbilityProgram.awaitingModes m).announce? (some indices)).isSome = true ↔ m.Valid indices := by
  simp only [announce?]
  by_cases h : m.Valid indices <;> simp [h]

end Qedh
