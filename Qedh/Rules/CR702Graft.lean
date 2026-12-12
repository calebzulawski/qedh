import Qedh.Model

namespace Qedh

/-- CR 702.58a–b. Expand one instance into its own entry rule and triggered
ability. Both are ordinary ability data and separate declarations stay separate. -/
def Ability.graft (amount : Nat) : List (Ability α) :=
  [.text (.staticRules {entersWith := [⟨.plusOne,.fixed amount,.controller⟩]}),
   .text (.triggered (.otherObject (.enters (.hasType .creature)))
     {instructions := [.mayMoveCounters .source .eventSubject (.kind .plusOne (some 1))]}
     (some (.matches .source (.both (.inZone .battlefield) (.hasCounter .plusOne)))))]

end Qedh
