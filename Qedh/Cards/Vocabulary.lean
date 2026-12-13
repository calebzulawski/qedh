import Qedh.Model

namespace Qedh.Cards

inductive Text | duringOwnSearch | opponentsCastFromHand | growth
  deriving Repr, DecidableEq

end Qedh.Cards
