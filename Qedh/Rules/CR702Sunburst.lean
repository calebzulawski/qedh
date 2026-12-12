import Qedh.Model

namespace Qedh

/-- CR 702.44a–b. Each declaration provides its own entry replacement. -/
def Ability.sunburst : Ability α := .text (.staticRules {sunburst := true})

/-- CR 702.44a. The caller supplies the face before type-changing effects. -/
def Face.sunburstCounter (face : Face α) : CounterKind :=
  if face.types.contains .creature then .plusOne else .named "charge"

end Qedh
