import Qedh.Abilities

namespace Qedh

/-- CR 702.21. The triggering player's identity comes from the occurrence.
Any amount in the price is evaluated as the triggered ability resolves. -/
def AbilityText.ward (cost : ResolutionCost []) : AbilityText :=
  .scoped (.only [.battlefield])
    (.triggered (.becomesTarget .thisObject (.controlledBy .opponents)) {
      instructions := [.unlessPays .triggeringPlayer cost .counterTargetingObject] })

def Ability.ward (cost : ResolutionCost []) : Ability α := .text (AbilityText.ward cost)

end Qedh
