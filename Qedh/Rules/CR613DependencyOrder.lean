import Qedh.Types

namespace Qedh.LayerOrder

/-- Positions distinguish occurrences even when two effects have identical text.
The positions are already in timestamp order within a layer and CDA group. -/
abbrev Occurrence (dependencies : List (List Nat)) := Fin dependencies.length

/-- A chain of dependencies among the effects still to apply. -/
inductive DependencyChain (dependencies : List (List Nat)) :
    Occurrence dependencies → Occurrence dependencies → Prop
  | self (i) : DependencyChain dependencies i i
  | direct {i j} : j.val ∈ dependencies[i.val] → DependencyChain dependencies i j
  | trans {i j k} : DependencyChain dependencies i j → DependencyChain dependencies j k →
      DependencyChain dependencies i k

/-- CR 613.8b. All outstanding prerequisites must belong to the same loop
as the candidate. An independent effect satisfies this immediately. -/
def MayApply (deps : List (List Nat)) (effect : Occurrence deps) : Prop :=
  ∀ prerequisite, DependencyChain deps effect prerequisite → DependencyChain deps prerequisite effect

/-- Among eligible occurrences, use timestamp order. -/
def NextEffect (deps : List (List Nat)) (effect : Occurrence deps) : Prop :=
  MayApply deps effect ∧ ∀ other, MayApply deps other → effect.val ≤ other.val

private abbrev Matrix (n : Nat) := Vector (Vector Bool n) n
private def table (f : Fin n → Fin n → Bool) : Matrix n := Vector.ofFn fun i => Vector.ofFn (f i)
private def link (m : Matrix n) (i j : Fin n) : Bool := m[i.val][j.val]
@[simp] private theorem link_table (f : Fin n → Fin n → Bool) (i j) :
    link (table f) i j = f i j := by simp [table, link]

-- One Floyd–Warshall pivot adds paths through k to the previous table.
private def connect (m : Matrix n) (k : Fin n) : Matrix n :=
  table fun i j => link m i j || (link m i k && link m k j)

private def paths (deps : List (List Nat)) : List (Occurrence deps) → Matrix deps.length
  | [] => table fun i j => i == j || deps[i.val].contains j.val
  | k :: ks => connect (paths deps ks) k

private theorem link_connect (m : Matrix n) (k i j : Fin n) :
    link (connect m k) i j ↔ link m i j ∨ link m i k ∧ link m k j := by simp [connect]

private theorem paths_sound {deps} (ks) (i j : Occurrence deps) :
    link (paths deps ks) i j → DependencyChain deps i j := by
  induction ks generalizing i j with
  | nil =>
    simp [paths]
    rintro (rfl | h)
    · exact .self _
    · exact .direct h
  | cons k ks ih =>
    rw [paths, link_connect]
    rintro (h | ⟨l,r⟩)
    · exact ih _ _ h
    · exact .trans (ih _ _ l) (ih _ _ r)

private theorem paths_include {deps} (ks) (i j : Occurrence deps) :
    (i = j ∨ j.val ∈ deps[i.val]) → link (paths deps ks) i j := by
  induction ks with
  | nil => simp [paths]
  | cons k ks ih => exact fun h => (link_connect ..).mpr (.inl (ih h))

private theorem paths_join {deps} (ks) {k : Occurrence deps} (through : k ∈ ks) (i j) :
    link (paths deps ks) i k → link (paths deps ks) k j → link (paths deps ks) i j := by
  induction ks generalizing i j with
  | nil => simp at through
  | cons p ks ih =>
    simp only [paths, link_connect] at *
    rcases List.mem_cons.mp through with rfl | older
    · grind
    · rintro (a | ⟨a,b⟩) (c | ⟨c,d⟩)
      · exact .inl (ih older _ _ a c)
      · exact .inr ⟨ih older _ _ a c,d⟩
      · exact .inr ⟨a,ih older _ _ b c⟩
      · exact .inr ⟨a,d⟩

private theorem all_occurrences (k : Fin n) : k ∈ List.finRange n := by
  simp [List.finRange, List.mem_ofFn]

private theorem paths_iff {deps} (i j : Occurrence deps) :
    link (paths deps (List.finRange deps.length)) i j ↔ DependencyChain deps i j := by
  refine ⟨paths_sound _ i j, fun h => ?_⟩
  induction h with
  | self => exact paths_include _ _ _ (.inl rfl)
  | direct h => exact paths_include _ _ _ (.inr h)
  | trans _ _ l r => exact paths_join _ (all_occurrences _) _ _ l r

private def eligible (m : Matrix n) (i : Fin n) : Bool :=
  (List.finRange n).all fun j => !link m i j || link m j i

private theorem eligible_iff {deps} (i : Occurrence deps) :
    eligible (paths deps (List.finRange deps.length)) i ↔ MayApply deps i := by
  simp [eligible, MayApply, List.all_eq_true, all_occurrences, ← Bool.not_eq_true,
    paths_iff, Classical.or_iff_not_imp_left]

/-- Every nonempty finite strict partial order has a minimal element. -/
private theorem exists_minimal (r : α → α → Prop) (irr : ∀ x, ¬r x x)
    (trans : ∀ {x y z}, r x y → r y z → r x z) (xs : List α) (nonempty : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, ¬r x y := by
  classical
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : xs = []
    · subst xs; exact ⟨x, by simp, by simpa using irr x⟩
    obtain ⟨b,mem,hb⟩ := ih empty
    by_cases bx : r b x
    · refine ⟨x, by simp, fun y mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | hy
      · exact irr _
      · exact fun xy => hb _ hy (trans bx xy)
    · refine ⟨b, by simp [mem], fun y h => ?_⟩
      rcases List.mem_cons.mp h with rfl | hy
      · exact bx
      · exact hb _ hy

private theorem exists_eligible (deps : List (List Nat)) (nonempty : 0 < deps.length) :
    ∃ i ∈ List.finRange deps.length, eligible (paths deps (List.finRange deps.length)) i := by
  classical
  let strict := fun i j => DependencyChain deps i j ∧ ¬DependencyChain deps j i
  have irr : ∀ i, ¬strict i i := fun i h => h.2 h.1
  have trans : ∀ {i j k}, strict i j → strict j k → strict i k :=
    fun a b => ⟨.trans a.1 b.1, fun rev => a.2 (.trans b.1 rev)⟩
  have live : List.finRange deps.length ≠ [] := by
    intro h
    have mem := all_occurrences (⟨0,nonempty⟩ : Fin deps.length)
    rw [h] at mem
    exact List.not_mem_nil mem
  obtain ⟨i,mem,minimal⟩ := exists_minimal strict irr trans _ live
  exact ⟨i,mem,(eligible_iff i).mpr fun j path => by
    apply Classical.byContradiction
    intro back
    exact minimal _ (all_occurrences j) ⟨path,back⟩⟩

private def firstEligible (deps : List (List Nat)) : Nat :=
  let all := List.finRange deps.length
  all.findIdx (eligible (paths deps all))

/-- CR 613.8b. The scheduler selects precisely the earliest effect whose
outstanding dependencies are all in its own dependency loop. -/
private theorem firstEligible_iff (deps : List (List Nat)) (i : Occurrence deps) :
    firstEligible deps = i.val ↔ NextEffect deps i := by
  let all := List.finRange deps.length
  let p := eligible (paths deps all)
  have bound : all.findIdx p < all.length := List.findIdx_lt_length_of_exists (exists_eligible deps (Nat.zero_lt_of_lt i.isLt))
  let chosen : Occurrence deps := ⟨all.findIdx p, by simpa [all] using bound⟩
  have get (j : Fin deps.length) (h : j.val < all.length) : all[j.val] = j := by simp [all]
  have picked : MayApply deps chosen := (eligible_iff _).mp (by
    have h := List.findIdx_getElem (p := p) (w := bound)
    rwa [get chosen bound] at h)
  have earliest (j : Occurrence deps) (ok : MayApply deps j) : chosen.val ≤ j.val := by
    apply Nat.le_of_not_gt
    intro late
    have lt : j.val < all.findIdx p := late
    have rejected := List.not_of_lt_findIdx lt
    rw [get j _] at rejected
    have accepted : p j := (eligible_iff _).mpr ok
    simp_all
  change chosen.val = i.val ↔ _
  constructor
  · intro h; have eq := Fin.ext h; subst i; exact ⟨picked,earliest⟩
  · intro h; exact Nat.le_antisymm (earliest _ h.1) (h.2 _ picked)

private theorem chain_from_independent {deps} {i j : Occurrence deps} (h : DependencyChain deps i j)
    (independent : deps[i.val] = []) : i = j := by
  induction h with
  | self => rfl
  | direct mem => simp_all
  | trans _ _ left right =>
    obtain rfl := left independent
    exact right independent

/-- An independent oldest effect is already first. Only compute transitive
dependencies when the oldest effect has a prerequisite. -/
def nextIndex (deps : List (List Nat)) : Nat :=
  if deps.head?.all List.isEmpty then 0 else firstEligible deps

private theorem nextIndex_eq_firstEligible {deps : List (List Nat)} (live : 0 < deps.length) :
    nextIndex deps = firstEligible deps := by
  unfold nextIndex
  split
  · rename_i h
    let first : Occurrence deps := ⟨0, live⟩
    have empty : deps[first.val] = [] := by
      cases deps with | nil => contradiction | cons row rows => simpa [first] using h
    apply Eq.symm
    apply (firstEligible_iff deps first).mpr
    exact ⟨fun j chain => (chain_from_independent chain empty) ▸ DependencyChain.self _,
      fun _ _ => Nat.zero_le _⟩
  · rfl

theorem nextIndex_in_range {deps : List (List Nat)} (live : 0 < deps.length) :
    nextIndex deps < deps.length := by
  rw [nextIndex_eq_firstEligible live]
  simpa [firstEligible] using List.findIdx_lt_length_of_exists (exists_eligible deps live)

/-- CR 613.8b. An occurrence is selected exactly when its outstanding
dependencies are in its own loop and it is earliest among eligible effects. -/
theorem nextIndex_iff (deps : List (List Nat)) (i : Occurrence deps) :
    nextIndex deps = i.val ↔ NextEffect deps i := by
  rw [nextIndex_eq_firstEligible (Nat.zero_lt_of_lt i.isLt), firstEligible_iff]

instance (deps : List (List Nat)) (i j : Occurrence deps) : Decidable (DependencyChain deps i j) :=
  decidable_of_iff _ (paths_iff i j)

instance (deps : List (List Nat)) (i : Occurrence deps) : Decidable (MayApply deps i) :=
  decidable_of_iff _ (eligible_iff i)

instance (deps : List (List Nat)) (i : Occurrence deps) : Decidable (NextEffect deps i) :=
  decidable_of_iff _ (nextIndex_iff deps i)

end Qedh.LayerOrder
