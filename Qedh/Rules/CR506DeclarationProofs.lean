import Qedh.Rules.CR509Blockers

/-! Whole-declaration specifications for CR 508.1d and 509.1c. -/

namespace Qedh

/-- CR 508.1g–h. Every required charge is included. Beyond those indices
the lock considers exactly the elections the active player made. -/
theorem PreparedCombat.elected_iff (p : PreparedCombat α) (cs : List CombatCostChoice) (i : Nat) :
    i ∈ (p.elections cs).map CombatCostChoice.charge ↔
      i < p.charges.length ∨ i ∈ cs.map CombatCostChoice.charge := by
  simp [PreparedCombat.elections, List.map_map, Function.comp_def]
  grind

/-- CR 508.1j / 509.1f. An explicit order accepted by the interpreter
contains precisely the locked components with their original multiplicities. -/
theorem LockedCombatCost.accepted_order_perm (costs : List LockedCombatCost) (order : List CombatPaymentPart)
    (nonempty : order ≠ []) (accepted : LockedCombatCost.paymentOrder? costs order = some ops) :
    order.Perm ((LockedCombatCost.components costs).map Prod.fst) := by
  by_cases h : order.Perm ((LockedCombatCost.components costs).map Prod.fst)
  · exact h
  · simp [LockedCombatCost.paymentOrder?, nonempty, h, guard, (show (failure : Option Unit) = none from rfl)] at accepted

/-- Every matching assignment contributes its charge to the lock, including
when a per-blocker charge is shared by several assignments. -/
theorem mem_blockCharges_iff (b : Board α) (pairs : List Block) (charge : CombatCharge) :
    charge ∈ (CombatDeclaration.blockers pairs).charges b ↔
      ∃ pair ∈ pairs, charge ∈ blockCharges b b.combatCostSources pair := by
  cases pairs <;> simp only [CombatDeclaration.charges, mem_eraseDups, List.mem_flatMap,
    List.not_mem_nil, false_and, exists_false]

theorem mem_attackCharges_iff (b : Board α) (attacks : List Attack) (charge : CombatCharge) :
    charge ∈ (CombatDeclaration.attackers attacks).charges b ↔
      ∃ a ∈ attacks, charge ∈ attackCharges b b.combatCostSources a := by
  cases attacks <;> simp only [CombatDeclaration.charges, mem_eraseDups, List.mem_flatMap,
    List.not_mem_nil, false_and, exists_false]

private theorem distinct_charges (xs : List CombatCharge) : xs.eraseDups.Nodup := by
  suffices h : ∀ seen : List CombatCharge, seen.Nodup →
      (List.eraseDupsBy.loop (· == ·) xs seen).Nodup by
    exact h [] (by simp)
  induction xs with
  | nil => exact fun seen h => (List.reverse_perm seen).nodup_iff.mpr h
  | cons x xs ih =>
    intro seen uniq
    simp only [List.eraseDupsBy.loop]
    split
    · exact ih seen uniq
    · apply ih
      simp_all
      grind

theorem CombatDeclaration.distinct_charges (d : CombatDeclaration) (b : Board α) :
    (d.charges b).Nodup := by
  cases d with
  | attackers xs => cases xs <;> first | exact Qedh.distinct_charges _ | exact List.nodup_nil
  | blockers xs => cases xs <;> first | exact Qedh.distinct_charges _ | exact List.nodup_nil

private theorem all_perm (p : β → Bool) {xs ys : List β} (h : xs.Perm ys) : xs.all p = ys.all p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor <;> intro ok x member
  · exact ok x (h.mem_iff.mpr member)
  · exact ok x (h.mem_iff.mp member)

private theorem any_perm (p : β → Bool) {xs ys : List β} (h : xs.Perm ys) : xs.any p = ys.any p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor <;> rintro ⟨x,member,ok⟩
  · exact ⟨x,h.mem_iff.mp member,ok⟩
  · exact ⟨x,h.mem_iff.mpr member,ok⟩

/-- Reordering-independent feasibility lets a client compare against arbitrary player proposals. -/
theorem maximalScore_iff [DecidableEq β] (rows groups : List (List β)) (feasible : List β → Prop)
    [DecidablePred feasible] (chosen : List β)
    (complete : ∀ {xs}, feasible xs → ∃ d ∈ combatSelections rows, d.Perm xs)
    (invariant : ∀ {xs ys}, xs.Perm ys → (feasible xs ↔ feasible ys)) :
    maximizesCombat rows groups (fun d => decide (feasible d)) chosen = true ↔
      ∀ other, feasible other → combatScore groups other ≤ combatScore groups chosen := by
  rw [maximizesCombat_iff]
  simp only [decide_eq_true_eq]
  constructor
  · intro max other ok
    obtain ⟨repr,mem,same⟩ := complete ok
    rw [← combatScore_perm groups same]
    exact max repr mem ((invariant same).mpr ok)
  · intro max other _ ok
    exact max other ok

theorem feasibleAttacks_perm {b : Board α} (same : xs.Perm ys) :
    FeasibleAttacks b p xs ↔ FeasibleAttacks b p ys := by
  have refs := same.map Attack.attacker
  simp only [FeasibleAttacks, AttackRestrictions, refs.nodup_iff, all_perm _ refs, refs.length_eq, all_perm _ same]

theorem blockRestrictions_perm {s : State α} (same : xs.Perm ys) :
    BlockRestrictions s b xs ↔ BlockRestrictions s b ys := by
  have refs := same.map (blockChoiceKey b)
  simp only [BlockRestrictions, menaceSatisfied, blockerCount, refs.nodup_iff, same.countP_eq, all_perm _ same, any_perm _ same]

theorem usesElectedAttackCosts_iff (s : State α) (elected : List CombatCharge) (rival : List Attack) :
    usesElectedAttackCosts s elected rival = true ↔
      ∀ charge ∈ ((CombatDeclaration.attackers rival).prepare s).charges, charge ∈ elected := by
  cases rival with
  | nil => simp [usesElectedAttackCosts, CombatDeclaration.prepare]
  | cons a tail =>
    simp only [usesElectedAttackCosts, CombatDeclaration.prepare, mem_attackCharges_iff,
      List.all_eq_true, List.contains_iff_mem]
    grind

theorem reserve_attack_perm (s : State α) (same : xs.Perm ys) :
    (CombatDeclaration.attackers xs).reserve s = (CombatDeclaration.attackers ys).reserve s := by
  have members (r : Ref) : (xs.map Attack.attacker).contains r = (ys.map Attack.attacker).contains r :=
    (same.map Attack.attacker).contains_eq
  simp only [CombatDeclaration.reserve, same.isEmpty_eq, members]

theorem usesElectedAttackCosts_perm (s : State α) (elected : List CombatCharge) (same : xs.Perm ys) :
    usesElectedAttackCosts s elected xs = usesElectedAttackCosts s elected ys := by
  simp only [usesElectedAttackCosts, reserve_attack_perm s same, all_perm _ same]

/-- CR 508.1d. Compare against all feasible declarations using only elected costs,
including every legal defender assignment and every input order. -/
theorem attackRequirementsMet_iff (s : State α) (b : Board α) (p : Player) (chosen : List Attack) :
    attackRequirementsMet s b p chosen = true ↔
    ∀ other, (FeasibleAttacks b p other ∧ usesElectedAttackCosts s ((CombatDeclaration.attackers chosen).prepare s).charges other = true) →
      let groups := attackRequirements b (attackOptions b p) b.combatRequirements
      combatScore groups other ≤ combatScore groups chosen := by
  unfold attackRequirementsMet
  dsimp only
  split
  · rename_i none
    have empty : attackRequirements b (attackOptions b p) b.combatRequirements = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro d hd
      simp only [Bool.not_eq_true'] at none
      have absent := List.any_eq_false.mp none d hd
      cases d with | mk r controller rule => cases rule <;> simp_all
    simp [empty,combatScore]
  · apply maximalScore_iff
    · exact fun h => feasible_attacks_represented h.1
    · intro xs ys same
      exact and_congr (feasibleAttacks_perm same) (by rw [usesElectedAttackCosts_perm s _ same])

/-- CR 509.1c. A blocker declaration has maximal score exactly when no
feasible assignment using only the elected costs scores higher. -/
theorem blockRequirementsMet_iff (s : State α) (b : Board α) (chosen : List Block) :
    blockRequirementsMet s b chosen = true ↔
    ∀ other, (BlockRestrictions s b other ∧ other.all (electedCharges (blockCharges b b.combatCostSources) chosen) = true) →
      let groups := blockRequirements s b (blockOptions s b) b.combatRequirements
      combatScore groups other ≤ combatScore groups chosen := by
  unfold blockRequirementsMet
  dsimp only
  split
  · rename_i none
    have empty : blockRequirements s b (blockOptions s b) b.combatRequirements = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro d hd
      simp only [Bool.not_eq_true'] at none
      have absent := List.any_eq_false.mp none d hd
      cases d with | mk r controller rule => cases rule <;> simp_all
    simp [empty,combatScore]
  · apply maximalScore_iff
    · exact fun h => feasible_blocks_represented h.1
    · intro xs ys same
      exact and_congr (blockRestrictions_perm same) (by rw [all_perm _ same])

end Qedh
