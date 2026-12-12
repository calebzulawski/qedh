import Qedh.Model

namespace Qedh

/-- CR 107.1c. An unbounded offer has no finite enumeration of answers. -/
def NumberOffer.admits : NumberOffer → Nat → Bool
  | .range minimum maximum, n => minimum ≤ n && maximum.all (n ≤ ·)
  | .pile groups, n => n < groups.length
  | .oneOf numbers, n => numbers.contains n

def NumberOffer.possible : NumberOffer → Bool
  | .range minimum maximum => maximum.all (minimum ≤ ·)
  | .pile groups => !groups.isEmpty
  | .oneOf numbers => !numbers.isEmpty

theorem NumberOffer.any_number (n : Nat) : (NumberOffer.range 0 none).admits n = true := by
  simp [admits]

end Qedh
