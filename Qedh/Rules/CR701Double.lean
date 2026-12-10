import Qedh.Rules.CR107Numbers
import Qedh.Rules.CR122Counters

namespace Qedh

/-- CR 701.10a–c and 701.11a–c. Doubling contributes one copy of the
observed characteristic, tripling two. Its sign is part of the contribution. -/
def Stats.bonusForMultiple (pt : Stats) (axes : List StatAxis) (factor : Nat) : Stats :=
  let copies := (factor : Int) - 1
  ⟨if axes.contains .power then copies * pt.power else 0,
   if axes.contains .toughness then copies * pt.toughness else 0⟩

theorem Stats.double_bonus (pt : Stats) (axes : List StatAxis) (axis : StatAxis) :
    (pt.bonusForMultiple axes 2).get axis = if axis ∈ axes then pt.get axis else 0 := by
  cases axis <;> simp [bonusForMultiple, Stats.get]

theorem Stats.triple_bonus (pt : Stats) (axes : List StatAxis) (axis : StatAxis) :
    (pt.bonusForMultiple axes 3).get axis = if axis ∈ axes then 2 * pt.get axis else 0 := by
  cases axis <;> simp [bonusForMultiple, Stats.get]

/-- Each affected creature contributes its own signed P/T from the same
derived board. Later changes to that board cannot change these bonuses. -/
def Board.statBonuses (board : Board α) (recipients : List Ref) (axes : List StatAxis) (factor : Nat) :
    List (Ref × Stats) :=
  board.filterMap fun o => do
    guard (recipients.contains o.ref && o.zone == .battlefield)
    return (o.ref, (← o.creatureStats).bonusForMultiple axes factor)

/-- CR 701.10d. Setting life to twice the previous total uses ordinary
life gain or loss, including for negative starting totals. -/
def Instruction.doubleLife (who : SinglePlayer slots) : Instruction slots :=
  .adjustLife (.one who) .set (.multiply (.constant 2) (.lifeTotal who))

/-- CR 701.10e. Snapshot the amount on each holder before placing any
counters. Replacements and triggers act on the resulting placement batch. -/
def State.doubleCounterRequests (s : State α) (actor : Player) (holders : List CounterHolder)
    (kind : CounterKind) : List CounterRequest :=
  holders.eraseDups.filterMap fun holder => do
    let count := (← s.countersAt? holder).count kind
    guard (count > 0)
    return ⟨holder, kind, count, some actor, true⟩

/-- CR 701.10f. Add another unit of the specified type for each one present. -/
def Instruction.doubleMana (who : SinglePlayer slots) (kind : Mana) : Instruction slots :=
  .addManaAmount (.one who) kind (.manaInPool who kind)

end Qedh
