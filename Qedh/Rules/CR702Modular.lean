import Qedh.Rules.CR109Objects

namespace Qedh

/-- CR 702.43 and 702.44c. An instance contributes its own entry counters
and a targeted trigger that reads the departing permanent's last inventory. -/
def Ability.modular (amount : ObjectQuantity) : List (Ability α) :=
  let artifactCreature := TargetSlot.object
    (ObjectDescription.permanent.select (.both (.hasType .artifact) (.hasType .creature)))
  let body := AbilityBody.withTargets [artifactCreature] fun recipient =>
    [.mayPutCountersBy (.target recipient) .plusOne (.objectQuantity .source (.counters .plusOne))]
  [.text (.staticRules {entersWith := [⟨.plusOne,amount,.controller⟩]}),
    .text (.triggered (.selfLeaves (some .graveyard) .any) body)]

end Qedh
