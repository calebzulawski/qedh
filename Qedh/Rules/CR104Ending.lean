import Qedh.Rules.CR113Abilities

namespace Qedh

/-- CR 104.2a, 104.3f, 104.4a in a duel. Losses and a direct win
in one event are adjudicated together. A sole survivor wins immediately. -/
def Outcome.ofEvent (losers : List Player) (winner : Option Player := none) : Option Outcome :=
  match losers.contains .one, losers.contains .two with
  | true, true => some .draw
  | true, false => some (.winner .two)
  | false, true => some (.winner .one)
  | false, false => winner.map .winner

theorem simultaneous_loss_overrides_win (p : Player) :
    Outcome.ofEvent [p] (some p) = some (.winner p.opponent) := by cases p <;> decide

theorem all_lose_draw (winner : Option Player) :
    Outcome.ofEvent [.one, .two] winner = some .draw := rfl

/-- CR 101.2, 104.2b, 104.3e. Apply active prohibitions on the board
immediately before the event, relative to each source's current controller. -/
def Board.permitsGameResult [DecidableEq α] (b : Board α) (book : Rulebook α)
    (action : GameResultAction) (p : Player) : Bool :=
  !b.any fun o => o.values.face.abilities.any fun a => match o.activeText? book a with
    | some (.staticRules rules) => rules.prohibitions.any fun
      | .gameResult kind who => kind == action && who.includes o.controllerOrOwner p
      | _ => false
    | _ => false

/-- CR 104.2a/b, 104.3e/f, 104.4a. First determine which explicit
wins and losses can happen. If a loss leaves only one player, that player
wins immediately even if an effect prohibits them from winning. -/
def Board.effectOutcome [DecidableEq α] (b : Board α) (book : Rulebook α)
    (losers : List Player) (winner : Option Player := none) : Option Outcome :=
  Outcome.ofEvent (losers.filter (b.permitsGameResult book .lose)) (winner.filter (b.permitsGameResult book .win))

end Qedh
