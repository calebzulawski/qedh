import Qedh.Model

namespace Qedh

/-- Read the derived board. A departing source's last known information
cannot keep a duration alive. The controller is the one fixed by the effect. -/
def DurationCondition.holds (b : Board α) (source : Ref) (p : Player) : DurationCondition → Bool
  | .source test players => (b.lookup source).any fun o =>
    players.all (fun ps => o.values.controller.any (ps.includes p)) && test.matches b o
  | .existsObject test players => b.any fun o =>
    players.all (fun ps => o.values.controller.any (ps.includes p)) && test.matches b o
  | .controls object controller => (b.lookup object).any fun o => o.values.controller == some controller

end Qedh
