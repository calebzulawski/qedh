import Qedh.Rules.CR120Damage
import Qedh.Rules.CR107Numbers

namespace Qedh

/-- CR 701.14a–d. Read both creatures on the same board. Their damage is
simultaneous and noncombat. Fighting oneself yields a single doubled hit. -/
def fightEvents (board : Board α) (first second : Ref) : List (DamageEvent α) := (do
  let a ← board.lookup first
  let b ← board.lookup second
  guard (a.zone == .battlefield && b.zone == .battlefield)
  let ap ← a.creatureStats
  let bp ← b.creatureStats
  let fromA : DamageEvent α := ⟨first, some a, .object second, ap.power.toNat, false⟩
  let fromB : DamageEvent α := ⟨second, some b, .object first, bp.power.toNat, false⟩
  return if first == second then [{fromA with amount := 2 * ap.power.toNat}] else [fromA, fromB]
  : Option (List (DamageEvent α))).getD []

def fightDuringResolution [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (targets : TargetBindings slots) (first second : ObjectOperand slots) : State α := Id.run do
  let some a := first.reference? s origin targets | return s
  let some b := second.reference? s origin targets | return s
  return dealDamage book s (fightEvents s.board a.ref b.ref) (some origin)

end Qedh
