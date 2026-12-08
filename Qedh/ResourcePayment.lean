namespace Qedh.ResourcePayment

/-- Remove one occurrence for each unit requested, preserving the order of the unused units. -/
def withdraw? [DecidableEq α] (pool : List α) : List α → Option (List α)
  | [] => some pool
  | unit :: rest =>
    if unit ∈ pool then withdraw? (pool.erase unit) rest else none

/-- The spent and unspent units account for the original pool, including multiplicities. -/
theorem balance [DecidableEq α] {pool spent remaining : List α}
    (paid : withdraw? pool spent = some remaining) :
    pool.Perm (spent ++ remaining) ∧ remaining.Sublist pool := by
  induction spent generalizing pool with
  | nil => simp [withdraw?] at paid; subst remaining; exact ⟨.refl _, .refl _⟩
  | cons unit rest ih =>
    by_cases available : unit ∈ pool
    · simp only [withdraw?, if_pos available] at paid
      obtain ⟨conservation, order⟩ := ih paid
      exact ⟨(List.perm_cons_erase available).trans (conservation.cons unit),
        order.trans List.erase_sublist⟩
    · simp [withdraw?, available] at paid

theorem can_withdraw_iff [DecidableEq α] (pool spent : List α) :
    (withdraw? pool spent).isSome = true ↔ ∃ unused, pool.Perm (spent ++ unused) := by
  constructor
  · intro h
    obtain ⟨remaining, paid⟩ := Option.isSome_iff_exists.mp h
    exact ⟨remaining, (balance paid).1⟩
  · rintro ⟨unused, covers⟩
    induction spent generalizing pool with
    | nil => rfl
    | cons unit rest ih =>
      have present : unit ∈ pool := covers.mem_iff.mpr (by simp)
      simp only [withdraw?, if_pos present]
      exact ih _ ((List.perm_cons_erase present).symm.trans covers).cons_inv

/-- Consecutive payments consume the same units as their concatenation. -/
theorem withdraw_append [DecidableEq α] (pool first second : List α) :
    withdraw? pool (first ++ second) =
      (withdraw? pool first).bind (fun remaining => withdraw? remaining second) := by
  induction first generalizing pool with
  | nil => rfl
  | cons unit rest ih =>
    by_cases h : unit ∈ pool <;> simp [withdraw?, h, ih]

end Qedh.ResourcePayment
