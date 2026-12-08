import Qedh.Types

namespace Qedh

/-- CR 300.2b, 308.1. A constraint on card definitions. A continuous effect
can subsequently remove a companion type from an object. -/
def TypeLine.hasKindredCompanion (line : TypeLine) : Bool :=
  !line.types.contains .kindred || line.types.any (· != .kindred)

theorem TypeLine.kindred_companion_iff (line : TypeLine) (kindred : CardType.kindred ∈ line.types) :
    line.hasKindredCompanion = true ↔ ∃ t ∈ line.types, t ≠ CardType.kindred := by
  simp [hasKindredCompanion, kindred]

end Qedh
