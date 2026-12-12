import Qedh.Model

namespace Qedh

/-- CR 702.156a. The entry replacement and the entry trigger both read
the X of the spell that became this permanent (CR 107.3m). -/
def Ability.ravenous : List (Ability α) :=
  [.text (.staticRules {entersWith := [⟨.plusOne,.announcedX,.controller⟩]}),
   .text (.triggered .selfEnters {instructions := [.drawCards .controller 1]}
     (some (.atLeast .announcedX (.constant 5))))]

end Qedh
