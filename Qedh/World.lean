import Qedh.Rules.CR613Layers
import Qedh.Rules.CR113Abilities

namespace Qedh

/-- A shared observation for all the premises of a single proposal. -/
structure Situation (α : Type) where
  game : State α
  board : Board α
  actor : Player
  deriving DecidableEq, Repr

end Qedh
