import Qedh.Rules.CR107Numbers

namespace Qedh

/-- Evaluate each printed division once on the proposed stack object. Each
body supplies its own totals, including each occurrence of a repeated mode. -/
def divisionBudgets? (s : State α) (origin : StackObject α) (bodies : List AbilityBody) :
    Option (List (TargetRange × Nat)) := do
  let perBody ← bodies.mapM fun body => do
    let ranges := body.targetSlots.filterMap fun | .divided r _ => some r | _ => none
    guard (ranges.length == body.divisionTotals.length)
    return ranges.zip (body.divisionTotals.map fun expr => (expr.eval s origin ⟨[], rfl⟩).toNat)
  return perBody.flatten

/-- CR 601.2d. Every divided occurrence gets exactly one announcement. The
counts are the canonical CR 601.2c counts, including groups of other kinds. -/
def divisionRequirements? (s : State α) (origin : StackObject α) (bodies : List AbilityBody)
    (counts : List Nat) : Option (List (Nat × Nat)) := do
  let budgets ← divisionBudgets? s origin bodies
  if budgets.isEmpty then return []
  let grouped := (bodies.flatMap AbilityBody.targetSlots).filter (·.groupRange?.isSome)
  guard (grouped.length == counts.length)
  let sizes := (grouped.zip counts).filterMap fun (slot,n) =>
    match slot with | .divided .. => some n | _ => none
  guard (sizes.length == budgets.length)
  return sizes.zip (budgets.map Prod.snd)

def ValidDivisions (requirements : List (Nat × Nat)) (shares : List TargetDivision) : Prop :=
  requirements.length = shares.length ∧
    ∀ p ∈ requirements.zip shares, p.2.Valid p.1.1 p.1.2

instance (rs : List (Nat × Nat)) (ds : List TargetDivision) : Decidable (ValidDivisions rs ds) :=
  inferInstanceAs (Decidable (_ ∧ _))

def divisionsFit (s : State α) (origin : StackObject α) (bodies : List AbilityBody)
    (counts : List Nat) (shares : List TargetDivision) : Bool :=
  (divisionRequirements? s origin bodies counts).any fun rs => decide (ValidDivisions rs shares)

theorem divisionsFit_iff (s : State α) (origin : StackObject α) (bodies : List AbilityBody)
    (counts : List Nat) (shares : List TargetDivision) :
    divisionsFit s origin bodies counts shares = true ↔
      ∃ rs, divisionRequirements? s origin bodies counts = some rs ∧ ValidDivisions rs shares := by
  simp [divisionsFit, Option.any_eq_true]

/-- A witness for a playability query when the player has not yet supplied a
division. Each target after the first receives one unit. -/
def TargetDivision.witness? (count total : Nat) : Option TargetDivision :=
  match count with
  | 0 => some []
  | k + 1 => if k < total then some ((total - k) :: List.replicate k 1) else none

theorem TargetDivision.witness_valid (count total : Nat) (shares : TargetDivision)
    (found : witness? count total = some shares) : shares.Valid count total := by
  cases count with
  | zero => simp [witness?] at found; subst shares; simp [Valid]
  | succ k =>
    simp only [witness?] at found
    split at found
    · cases found
      simp [Valid]
      omega
    · contradiction

theorem TargetDivision.conserves {shares : TargetDivision} {count total : Nat}
    (valid : shares.Valid count total) (chosen : count ≠ 0) :
    shares.length = count ∧ (∀ n ∈ shares, 0 < n) ∧ shares.sum = total :=
  ⟨valid.1, valid.2.1, valid.2.2.resolve_left chosen⟩

end Qedh
