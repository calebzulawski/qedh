import Qedh.Cards

namespace Qedh.Examples
open Cards

/-- A family of positions with one card and an arbitrary floating mana pool. -/
def loneWurmSearch (p : Player) (pool : List Mana) : State Text where
  cards := [{ printed := panglacialWurm, owner := p, place := .library }]
  window := .searching p p
  mana := (PerPlayer.both []).set p pool

set_option maxHeartbeats 8000000 in
/-- An exact characterization for either player and every possible mana pool. -/
theorem loneWurm_iff (p : Player) (pool : List Mana) :
    Legal book (loneWurmSearch p pool) p (.cast ⟨0, 0⟩ []) ↔
      7 ≤ pool.length ∧ 2 ≤ pool.count (.colored .green) := by
  calc
    _ ↔ Payable pool { generic := 5, exact := [.colored .green, .colored .green] } := by
      cases p <;> exact
        ⟨fun ⟨_, _, _, _, _, _, _, funded⟩ => CanFund.no_sources.mp funded.2,
         fun paid => ⟨rfl, ⟨rfl, (by decide : TurnStep.precombatMain ≠ .untap), fun h => by contradiction⟩,
           rfl, Or.inr rfl, rfl, rfl, rfl, rfl, CanFund.pool paid⟩⟩
    _ ↔ _ := by simp [Payable]

end Qedh.Examples
