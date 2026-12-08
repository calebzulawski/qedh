import Qedh.Rules.CR113Abilities

namespace Qedh

/-- CR 402.2, 613.11. Collect rules for this player from the derived objects.
An unlimited hand remains unlimited under any number of additive changes. -/
def Board.maximumHandSize [DecidableEq α] (board : Board α) (book : Rulebook α) (p : Player)
    (base : Int := 7) : Option Nat := Id.run do
  let mut total := base
  for source in board do
    if source.zone == .command && source.card.owner == p && source.values.face.types.contains .vanguard then
      total := total + source.values.face.handModifier.getD 0
    for ability in source.values.face.abilities do
      let some (.staticRules rules) := source.activeText? book ability | continue
      for (players,change) in rules.handSizeChanges do
        if players.includes source.controllerOrOwner p then
          match change with
          | .unlimited => return none
          | .add delta => total := total + delta
  return some total.toNat

/-- CR 514.1. The cleanup step and the legality judgment ask the same question. -/
def Board.excessHandCards [DecidableEq α] (board : Board α) (book : Rulebook α) (p : Player)
    (base : Int) : Nat :=
  match board.maximumHandSize book p base with
  | none => 0
  | some limit => (board.handCards p).length - limit

end Qedh
