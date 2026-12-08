import Qedh.Rules.CR102Players

namespace Qedh

/-- CR 801.2a–c. Take the minimum distance in either direction around the
table as seated when the turn begins. The same table can use a different
radius for each player. An absent seat has no range. -/
def Seating.rangeOfInfluence [DecidableEq ι] (seats : Seating ι) (player : ι) (radius : Nat) : List ι :=
  let ps := seats.players
  if player ∈ ps then
    let center := ps.idxOf player
    ps.zipIdx.filterMap fun (p,i) =>
      let distance := max center i - min center i
      if min distance (ps.length - distance) ≤ radius then some p else none
  else []

/-- CR 508.7c–e, 801.3. A single chosen defending player and the turn's
range of influence constrain which opponents can defend. The controller of a
planeswalker or protector of a battle supplies the relevant defending seat. -/
def Seating.reselectionSeats [DecidableEq ι] (seats : Seating ι) (attacker : ι)
    (chosen : Option ι := none) (influence : Option (List ι) := none) : List ι :=
  (seats.opponents attacker).filter fun p =>
    chosen.all (· == p) && influence.all (·.contains p)

theorem Seating.reselectionSeats_iff [DecidableEq ι] (seats : Seating ι) (a p : ι)
    (chosen : Option ι) (influence : Option (List ι)) :
    p ∈ seats.reselectionSeats a chosen influence ↔
      p ∈ seats.opponents a ∧ (∀ c ∈ chosen, c = p) ∧ (∀ r ∈ influence, p ∈ r) := by
  cases chosen <;> cases influence <;> simp [reselectionSeats]

@[simp] theorem duel_reselectionSeats (attacker : Player) :
    duelSeating.reselectionSeats attacker = [attacker.opponent] := by cases attacker <;> decide

end Qedh
