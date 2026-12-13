import Qedh.Abilities

namespace Qedh

/-- CR 702.59a. The destination belongs to the controller of the trigger.
Both branches refer to the graveyard incarnation that produced it. -/
def AbilityText.recover (price : ResolutionCost []) : AbilityText :=
  .scoped (.only [.graveyard]) (.triggered
    (.entersGraveyardFromBattlefield .controller (.hasType .creature))
    {instructions := [.ifPaysCost .controller .optional price
      (.returnToHand .source) (.exileObjects .source)]})

end Qedh
