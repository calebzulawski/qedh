namespace Qedh

/-- CR 614.1b. The outcome for one proposed occurrence. Skipping produces
no event. Any remaining skips wait for later matching occurrences. -/
inductive SkipResult (α : Type) where
  | occurs (event : α)
  | skipped (remaining : Nat)
  deriving DecidableEq, Repr

def replaceSkipped (event : α) : Nat → SkipResult α
  | 0 => .occurs event
  | n + 1 => .skipped n

theorem replaceSkipped_occurs_iff (event actual : α) (count : Nat) :
    replaceSkipped event count = .occurs actual ↔ count = 0 ∧ event = actual := by
  cases count <;> simp [replaceSkipped]

theorem replaceSkipped_skips_iff (event : α) (count remaining : Nat) :
    replaceSkipped event count = .skipped remaining ↔ count = remaining + 1 := by
  cases count <;> simp [replaceSkipped]

end Qedh
