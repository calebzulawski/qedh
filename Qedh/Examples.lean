import Qedh.Cards

namespace Qedh.Examples
open Cards

/-- A family of positions with one card and an arbitrary floating mana pool. -/
def loneWurmSearch (p : Player) (pool : List Mana) : State Text where
  cards := [{ printed := panglacialWurm, owner := p, place := .library }]
  window := .searching p p
  mana := (PerPlayer.both []).set p pool

-- Direct unfolding is faster for the concrete board and its projections.
set_option smartUnfolding false in
/-- An exact characterization for either player and every possible mana pool. -/
theorem loneWurm_iff (p : Player) (pool : List Mana) :
    Legal book (loneWurmSearch p pool) p (.cast ⟨0, 0⟩ []) ↔
      7 ≤ pool.length ∧ 2 ≤ pool.count (.colored .green) := by
  -- The search permission and announcement checks reduce on the fixed board.
  cases p <;>
    change ((none : Option Outcome) = none ∧
      (true = true ∧ TurnStep.precombatMain ≠ .untap ∧ (false = true → _)) ∧
      false = false ∧ (_ ∨ true = true) ∧ true = true ∧ true = true ∧ true = true ∧
      true = true ∧ CanFund {generic := 5, exact := [.colored .green, .colored .green]} pool []) ↔ _
  all_goals simp [Payable]

end Qedh.Examples
