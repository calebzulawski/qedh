import Qedh.Rules.CR106Payment

namespace Qedh

/-- CR 118.3 and 601.2g–h for independent one-unit sources. A derivation
assigns each requested unit to a distinct occurrence in the supply. A supply
entry has its possible outputs and, for a permanent, its reference.
A generic request accepts any output. -/
inductive Payment.Assignment : List (Option Mana) → List (Option Ref × List Mana) → Payment → Prop where
  | nil (sources) : Assignment [] sources {}
  | unit {symbol rest sources} (source : Option Ref × List Mana) (mana : Mana) {tail : Payment}
      (available : source ∈ sources) (produces : mana ∈ source.2)
      (accepts : symbol = none ∨ symbol = some mana)
      (following : Assignment rest (sources.erase source) tail) :
      Assignment (symbol :: rest) sources
        { taps := match source.1 with | some r => (r,mana) :: tail.taps | none => tail.taps
          spent := mana :: tail.spent }

private theorem matches_symbol (symbol : Option Mana) (mana : Mana) :
    symbol.all (· == mana) = true ↔ symbol = none ∨ symbol = some mana := by
  cases symbol <;> simp

/-- Every payment emitted by the planner can be reconstructed from available units. -/
theorem Payment.choose_sound {needs : List (Option Mana)} {sources : List (Option Ref × List Mana)}
    {p : Payment} (selected : choose? needs sources = some p) : Assignment needs sources p := by
  induction needs generalizing sources p with
  | nil =>
    simp only [choose?, Option.some.injEq] at selected
    subst p
    exact .nil sources
  | cons symbol rest ih =>
    obtain ⟨before, src, after, eq, chosen, _⟩ := List.findSome?_eq_some_iff.mp selected
    obtain ⟨m, output, remaining⟩ := Option.bind_eq_some_iff.mp chosen
    obtain ⟨tail, funded, hp⟩ := Option.bind_eq_some_iff.mp remaining
    cases Option.some.inj hp
    apply Assignment.unit src m
    · simp [eq]
    · exact List.mem_of_find?_eq_some output
    · exact (matches_symbol symbol m).mp (List.find?_some (p := fun k => symbol.all (· == k)) output)
    · exact ih funded

/-- The planner finds a payment whenever the supply admits an assignment. -/
theorem Payment.choose_complete {needs : List (Option Mana)} {sources : List (Option Ref × List Mana)}
    {p : Payment} (assignment : Assignment needs sources p) : (choose? needs sources).isSome := by
  induction assignment with
  | nil => simp [choose?]
  | @unit symbol rest sources src m tail available produces accepts following ih =>
    rw [choose?, List.findSome?_isSome_iff]
    refine ⟨src, available, ?_⟩
    have head : (src.2.find? (fun k => symbol.all (· == k))).isSome :=
      List.find?_isSome.mpr ⟨m,produces,(matches_symbol symbol m).mpr accepts⟩
    cases h : src.2.find? (fun k => symbol.all (· == k)) <;> simp [h] at head ⊢
    cases h : choose? rest (sources.erase src) <;> simp [h] at ih ⊢

/-- Feasibility for the independent supplies passed to the payment planner. -/
theorem Payment.choose_iff_assignment (needs : List (Option Mana)) (sources : List (Option Ref × List Mana)) :
    (choose? needs sources).isSome ↔ ∃ p, Assignment needs sources p := by
  constructor
  · intro found
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp found
    exact ⟨p,choose_sound hp⟩
  · rintro ⟨p,hp⟩
    exact choose_complete hp

private theorem Payment.Assignment.spending {needs sources p} (h : Payment.Assignment needs sources p) :
    p.spent.length = needs.length ∧ ∀ m, needs.count (some m) ≤ p.spent.count m := by
  induction h with
  | nil => simp
  | @unit symbol rest sources src unit tail available produces accepts following ih =>
    refine ⟨by simpa using ih.1, ?_⟩
    intro m
    rcases accepts with rfl | rfl
    · simpa using Nat.le_trans (ih.2 m) (List.count_le_count_cons (b := unit))
    · by_cases same : unit = m
      · subst m
        simpa using ih.2 unit
      · simpa [List.count_cons, same] using ih.2 m

/-- Applied to a locked mana cost, the planner spends exactly its size
and supplies all the specifically required kinds. -/
theorem Payment.choose_pays {cost : Cost} {sources : List (Option Ref × List Mana)} {p : Payment}
    (chosen : choose? (cost.exact.map some ++ List.replicate cost.generic none) sources = some p) :
    p.spent.length = cost.exact.length + cost.generic ∧ Payable p.spent cost := by
  have ⟨size,counts⟩ := (choose_sound chosen).spending
  simp only [List.length_append, List.length_map, List.length_replicate] at size
  refine ⟨size, Nat.le_of_eq size.symm, ?_⟩
  intro m _
  have mapCount (xs : List Mana) : (xs.map some).count (some m) = xs.count m := by
    induction xs with
    | nil => rfl
    | cons x xs ih => by_cases h : x = m <;> simp_all
  simpa [mapCount, List.count_replicate] using counts m


private def pooledUnit (m : Mana) : Option Ref × List Mana := (none,[m])

private theorem erase_pooled_unit (pool : List Mana) (m : Mana) :
    (pool.map pooledUnit).erase (pooledUnit m) = (pool.erase m).map pooledUnit := by
  induction pool with
  | nil => rfl
  | cons a pool ih =>
    by_cases same : a = m
    · subst m; simp
    · have distinct : pooledUnit a ≠ pooledUnit m := by simpa [pooledUnit] using same
      simp [same, distinct, ih]

private theorem choose_from_pool_cons (symbol : Option Mana) (rest : List (Option Mana)) (pool : List Mana) :
    (Payment.choose? (symbol :: rest) (pool.map pooledUnit)).isSome ↔
      ∃ m ∈ pool, (symbol = none ∨ symbol = some m) ∧
        (Payment.choose? rest ((pool.erase m).map pooledUnit)).isSome := by
  rw [Payment.choose?, List.findSome?_isSome_iff]
  have inPool (P : (Option Ref × List Mana) → Prop) :
      (∃ x ∈ pool.map pooledUnit, P x) ↔ ∃ m ∈ pool, P (pooledUnit m) := by
    constructor
    · rintro ⟨x,hx,hp⟩
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
      exact ⟨m,hm,hp⟩
    · rintro ⟨m,hm,hp⟩
      exact ⟨pooledUnit m,List.mem_map_of_mem hm,hp⟩
  rw [inPool]
  simp only [erase_pooled_unit]
  apply exists_congr
  intro m
  apply and_congr_right
  intro member
  cases symbol with
  | none =>
    cases h : Payment.choose? rest ((pool.erase m).map pooledUnit) <;> simp [pooledUnit]
  | some required =>
    by_cases same : required = m <;> cases h : Payment.choose? rest ((pool.erase m).map pooledUnit) <;>
      simp_all [pooledUnit]

/-- Paying one exact unit removes one occurrence of that kind from the pool. -/
theorem exact_unit_payable (pool : List Mana) (m : Mana) (rest : List Mana) (generic : Nat) :
    Payable pool ⟨m :: rest, generic⟩ ↔ m ∈ pool ∧ Payable (pool.erase m) ⟨rest,generic⟩ := by
  constructor
  · rintro ⟨enough,colors⟩
    have needsM := colors m List.mem_cons_self
    simp only [List.count_cons_self] at needsM
    have member : m ∈ pool := List.count_pos_iff.mp (by omega)
    refine ⟨member, ?_, ?_⟩
    · rw [List.length_erase_of_mem member]
      simp at enough ⊢
      omega
    · intro color hc
      have n := colors color (List.mem_cons_of_mem m hc)
      by_cases same : color = m
      · subst color; simp; omega
      · simpa [List.count_erase_of_ne same, List.count_cons_of_ne (Ne.symm same)] using n
  · rintro ⟨member,enough,colors⟩
    constructor
    · rw [List.length_erase_of_mem member] at enough
      have nonempty := List.length_pos_of_mem member
      simp at enough ⊢
      omega
    · intro color _
      have n : rest.count color ≤ (pool.erase m).count color := by
        by_cases hc : color ∈ rest
        · exact colors color hc
        · simp [List.count_eq_zero_of_not_mem hc]
      by_cases same : color = m
      · subst color
        have pos := List.count_pos_iff.mpr member
        simp at n ⊢
        omega
      · simpa [List.count_erase_of_ne same, List.count_cons_of_ne (Ne.symm same)] using n

private theorem choose_generic (pool : List Mana) (n : Nat) :
    (Payment.choose? (List.replicate n none) (pool.map pooledUnit)).isSome ↔ n ≤ pool.length := by
  induction n generalizing pool with
  | zero => simp [Payment.choose?]
  | succ n ih =>
    rw [List.replicate_succ, choose_from_pool_cons]
    simp only [true_or, true_and, ih]
    constructor
    · rintro ⟨m,hm,h⟩
      rw [List.length_erase_of_mem hm] at h
      have pos := List.length_pos_of_mem hm
      omega
    · intro enough
      cases pool with
      | nil => simp at enough
      | cons m pool => exact ⟨m,List.mem_cons_self,by simpa using enough⟩

/-- CR 601.2h. With only floating mana, checking the multiplicity of each required kind
and the total pool size is equivalent to constructing an executable payment. -/
theorem Payment.choose_from_pool_iff (cost : Cost) (pool : List Mana) :
    (choose? (cost.exact.map some ++ List.replicate cost.generic none)
      (pool.map fun m => (none,[m]))).isSome ↔ Payable pool cost := by
  rcases cost with ⟨exactCost,generic⟩
  change (choose? (exactCost.map some ++ List.replicate generic none) (pool.map pooledUnit)).isSome ↔ _
  induction exactCost generalizing pool with
  | nil => simpa [Payable] using choose_generic pool generic
  | cons required rest ih =>
    simp [choose_from_pool_cons, ih, exact_unit_payable]
    grind

end Qedh
