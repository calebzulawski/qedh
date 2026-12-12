import Qedh.Rules.CR701Shuffle

namespace Qedh

/-- CR 721.3d, 701.24c. The move and shuffle finish the resolving Omen.
The library is shuffled even if another replacement redirects the move. -/
def finishOmen [DecidableEq α] (book : Rulebook α) (s : State α) (spell : Object α) : State α :=
  let moved := recordCardDepartures book s (s.moveToTop spell.ref .library) [spell.ref]
  beginShuffle book moved (.spell spell) spell.controllerOrOwner spell.card.owner []

end Qedh
