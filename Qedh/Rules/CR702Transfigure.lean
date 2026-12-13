import Qedh.Abilities

namespace Qedh

/-- CR 702.71a. The source is sacrificed as a cost, and the search reads
its mana value from the pre-payment incarnation. -/
def AbilityText.transfigure (price : ResourcePrice) : AbilityText :=
  let sacrifice : ObjectOperand [] := .mentioned (.zonePayment 0 .before)
  .scoped (.only [.battlefield]) (.activated
    {mana := price.mana, life := price.life, zoneCosts := [.source .sacrifice]}
    {instructions := [
      .search {quality := .sameManaValueAmong sacrifice (.hasType .creature)}
        (.putOnBattlefield (.onlyMember .boundObjects) .controller),
      .shuffleLibrary .controller .controller]} .asSorcery)

end Qedh
