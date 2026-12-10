import Qedh.Rules.CR113Abilities

namespace Qedh

/-- CR 402.2. Keep finite limits signed until all changes have applied.
An additive change preserves an unlimited hand. An exact limit replaces it. -/
def HandSizeChange.applyTo (limit : Option Int) : HandSizeChange → Option Int
  | .add delta => limit.map (· + delta)
  | .set n => some (n : Int)
  | .unlimited => none

/-- A setting supersedes every earlier change. Later changes still apply. -/
theorem HandSizeChange.set_overrides (base : Option Int) (earlier later : List HandSizeChange) (n : Nat) :
    (earlier ++ .set n :: later).foldl applyTo base = later.foldl applyTo (some (n : Int)) := by
  simp [List.foldl_append, applyTo]

/-- CR 613.7a. Static text uses the later of the source's timestamp and
the effect granting the ability. Retimestamping a source preserves the
relative order of abilities it acquired at different times. -/
private def handRuleOrder (source : Object α) (ability : Ability α) : Nat × Nat :=
  let granted := match ability with
    | .text _ t | .named _ t => t
    | .linked link _ => link.acquiredAt
    | _ => none
  let time := granted.getD 0
  (max (max source.card.objectTimestamp source.card.attachmentTimestamp) time, time)

/-- CR 402.2, 613.11. Vanguard modifies the starting limit. Apply active
hand-size effects in timestamp order after deriving the board. -/
def Board.maximumHandSize [DecidableEq α] (board : Board α) (book : Rulebook α) (p : Player)
    (base : Int := 7) : Option Nat := Id.run do
  let mut total := base
  let mut changes := #[]
  for source in board do
    if source.zone == .command && source.card.owner == p && source.values.face.types.contains .vanguard then
      total := total + source.values.face.handModifier.getD 0
    for ability in source.values.face.abilities do
      let some (.staticRules rules) := source.activeText? book ability | continue
      for (players,change) in rules.handSizeChanges do
        if players.includes source.controllerOrOwner p then
          changes := changes.push (handRuleOrder source ability, change)
  let ordered := orderedBy (fun a b =>
    a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 ≤ b.1.2)) changes.toList
  return (ordered.foldl (fun limit entry => entry.2.applyTo limit) (some total)).map Int.toNat

/-- CR 514.1. The cleanup step and the legality judgment ask the same question. -/
def Board.excessHandCards [DecidableEq α] (board : Board α) (book : Rulebook α) (p : Player)
    (base : Int) : Nat :=
  match board.maximumHandSize book p base with
  | none => 0
  | some limit => (board.handCards p).length - limit

/-- CR 514.1 and 703.4n. Removing exactly the excess leaves the smaller of
the current hand and its limit, or the whole hand when it is unlimited. -/
theorem Board.hand_size_after_cleanup [DecidableEq α] (board : Board α) (book : Rulebook α)
    (p : Player) (base : Int) :
    (board.handCards p).length - board.excessHandCards book p base =
      ((board.maximumHandSize book p base).map (min (board.handCards p).length)).getD
        (board.handCards p).length := by
  unfold excessHandCards
  cases board.maximumHandSize book p base with
  | none => simp
  | some n => simp only [Option.map_some, Option.getD_some]; omega

end Qedh
