import Qedh.Rules.CR102Players

namespace Qedh

inductive PrioritySide (ι : Type) | player (seat : ι) | team (id : Nat)
  deriving DecidableEq, Repr

def Seat.prioritySide (shared : Bool) (seat : Seat ι) : PrioritySide ι :=
  if shared then seat.team.elim (.player seat.player) PrioritySide.team else .player seat.player

/-- The remaining sides that must pass before resolving or advancing. A
fresh action starts a new round at the side that took it. -/
structure PriorityRound (ι : Type) where
  seating : Seating ι
  shared : Bool
  remaining : List (PrioritySide ι)
  deriving DecidableEq, Repr

def Seating.priorityRound [DecidableEq ι] (seats : Seating ι) (shared : Bool) (first : ι) : PriorityRound ι :=
  let table := seats.first :: seats.second :: seats.others
  let sides := (table.map (Seat.prioritySide shared)).eraseDups
  let order := match table.find? (·.player == first) with
    | some seat => sides.rotateLeft (sides.idxOf (seat.prioritySide shared))
    | none => []
  ⟨seats, shared, order⟩

def PriorityRound.holders [DecidableEq ι] (round : PriorityRound ι) : List ι :=
  let seats := round.seating
  ((seats.first :: seats.second :: seats.others).filter
    (fun seat => some (seat.prioritySide round.shared) == round.remaining.head?)).map Seat.player

def PriorityRound.act? [DecidableEq ι] (round : PriorityRound ι) (p : ι) : Option (PriorityRound ι) := do
  guard (round.holders.contains p)
  return round.seating.priorityRound round.shared p

/-- CR 805.5a/b. Every member of the current side must decline. An empty
remainder means all sides passed in succession. -/
def PriorityRound.pass? [DecidableEq ι] (round : PriorityRound ι)
    (decline : List ι) : Option (PriorityRound ι) := do
  let _ :: rest := round.remaining | none
  let holders := round.holders
  guard (!holders.isEmpty && decide (decline.Perm holders))
  return {round with remaining := rest}

theorem duel_priority_round (p : Player) :
    (duelSeating.priorityRound false p).remaining = [.player p, .player p.opponent] := by cases p <;> decide

theorem duel_pass_order (p : Player) :
    let first := duelSeating.priorityRound false p
    (do
      let next ← first.pass? [p]
      let last ← next.pass? [p.opponent]
      return (next.holders, last.remaining)) = some ([p.opponent], []) := by cases p <;> decide

end Qedh
