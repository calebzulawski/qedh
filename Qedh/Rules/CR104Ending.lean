import Qedh.Model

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

end Qedh
