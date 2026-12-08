import Qedh.Types

namespace Qedh

/-- Seats are in default turn order. A missing team denotes an individual seat. -/
structure Seat (ι : Type) where
  player : ι
  team : Option Nat := none
  deriving DecidableEq, Repr

structure Seating (ι : Type) where
  first : Seat ι
  second : Seat ι
  others : List (Seat ι) := []
  unique : ((first :: second :: others).map Seat.player).Nodup
  deriving DecidableEq, Repr

def Seating.players (t : Seating ι) := (t.first :: t.second :: t.others).map Seat.player

def Seating.multiplayer (t : Seating ι) := !t.others.isEmpty

/-- CR 101.4, 102.1, 103.1. Start at the active seat and wrap around the table. -/
def Seating.apnap [DecidableEq ι] (t : Seating ι) (active : ι) : List ι :=
  let seats := t.players
  if active ∈ seats then seats.rotateLeft (seats.idxOf active) else []

def Seating.yourTeam [DecidableEq ι] (t : Seating ι) (p : ι) : List ι := Id.run do
  let seats := t.first :: t.second :: t.others
  let some seat := seats.find? (·.player == p) | return []
  if !t.multiplayer || seat.team.isNone then return [p]
  return (seats.filter (·.team == seat.team)).map Seat.player

def Seating.teammates [DecidableEq ι] (t : Seating ι) (p : ι) : List ι :=
  (t.yourTeam p).erase p

def Seating.opponents [DecidableEq ι] (t : Seating ι) (p : ι) : List ι :=
  if p ∈ t.players then t.players.filter (!(t.yourTeam p).contains ·) else []

def duelSeating : Seating Player := ⟨⟨.one, none⟩, ⟨.two, none⟩, [], by decide⟩

theorem duel_order (active : Player) : duelSeating.apnap active = [active, active.opponent] := by
  cases active <;> decide

theorem duel_opponents (p : Player) : duelSeating.opponents p = [p.opponent] := by
  cases p <;> decide

/-- CR 101.4d. Recompute the first outstanding seat after each declaration,
including a new request directed at an earlier player. -/
def Seating.nextChooser? [DecidableEq ι] (t : Seating ι) (active : ι) (waiting : List ι) : Option ι :=
  (t.apnap active).find? waiting.contains

end Qedh
