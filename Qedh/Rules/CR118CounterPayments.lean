import Qedh.Rules.CR603Events

namespace Qedh

/-- CR 118.3, 122. Counters can pay an exact cost only when the full quantity
can be removed from its live holder. -/
def removeExactCounters? [DecidableEq α] (book : Rulebook α) (s : State α)
    (p : Player) (holder : CounterHolder) (kind : CounterKind) (amount : Nat) : Option (State α) := do
  let before ← s.countersAt? holder
  guard (amount ≤ before.count kind)
  let board := s.board
  let request : CounterRequest := ⟨holder, kind, -(amount : Int), some p, false⟩
  guard (request.actual book board (before.count kind) == request.delta)
  return changeCounterBatch book board s [request]

theorem removeExactCounters?_of_shortfall [DecidableEq α] (book : Rulebook α) (s : State α)
    (p : Player) (holder : CounterHolder) (kind : CounterKind) (amount : Nat)
    {inventory : List CounterKind} (present : s.countersAt? holder = some inventory)
    (shortfall : inventory.count kind < amount) :
    removeExactCounters? book s p holder kind amount = none := by
  simp [removeExactCounters?, present, guard, Nat.not_le_of_lt shortfall]

end Qedh
