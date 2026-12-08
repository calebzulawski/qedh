import Qedh.ExampleGame
import Qedh.Play

open Qedh Qedh.ExampleGame

def main : IO Unit := do
  let some s := initial | throw (IO.userError "Invalid opening transcript")
  IO.println s!"White vs green: {s.cards.length} cards, opening hands of {
    (s.board.inZone (.hand .one)).length} and {(s.board.inZone (.hand .two)).length}."
  let mut position := s
  for (m, i) in moves.zipIdx do
    match Play.applyMove Cards.book position m with
    | .ok next => position := next
    | .error e => throw (IO.userError s!"Move {i + 1}: {repr e}")
  IO.println s!"{moves.length} legal moves. Turn {position.turn}, life totals {
    position.life .one} and {position.life .two}. Outcome: {repr position.outcome}."
  unless position.outcome == some (.winner .one) do throw (IO.userError "Expected lethal combat")
