import Qedh.Model

namespace Qedh

/-- CR 616.1a–e, in the order in which applicable effects must be chosen. -/
inductive ReplacementClass | selfReplacement | entryController | entryCopy | entryBackFace | ordinary
  deriving DecidableEq, Repr

def ReplacementClass.rank : ReplacementClass → Nat
  | .selfReplacement => 0 | .entryController => 1 | .entryCopy => 2 | .entryBackFace => 3 | .ordinary => 4

/-- The caller supplies the unused occurrences and their applicability to the
current event. Ties remain distinct choices for the affected player. -/
def replacementOptions (unused : List ρ) (applies : ρ → Bool) (kind : ρ → ReplacementClass) : List ρ :=
  let applicable := unused.filter applies
  applicable.filter fun x => applicable.all fun y => (kind x).rank ≤ (kind y).rank

theorem replacementOptions_iff (unused : List ρ) (applies : ρ → Bool) (kind : ρ → ReplacementClass) (x : ρ) :
    x ∈ replacementOptions unused applies kind ↔
      x ∈ unused ∧ applies x = true ∧ ∀ y ∈ unused, applies y = true → (kind x).rank ≤ (kind y).rank := by
  unfold replacementOptions
  constructor
  · intro h
    obtain ⟨member,first⟩ := List.mem_filter.mp h
    exact ⟨(List.mem_filter.mp member).1, (List.mem_filter.mp member).2, fun y hy yes =>
      of_decide_eq_true (List.all_eq_true.mp first y (List.mem_filter.mpr ⟨hy,yes⟩))⟩
  · rintro ⟨member,yes,first⟩
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨member,yes⟩, List.all_eq_true.mpr fun y hy =>
      decide_eq_true (first y (List.mem_filter.mp hy).1 (List.mem_filter.mp hy).2)⟩

end Qedh
