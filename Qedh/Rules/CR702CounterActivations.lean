import Qedh.Model

namespace Qedh

/-- CR 702.87a. The price is paid during activation. The level counter is
placed on the same live permanent when the ability resolves. -/
def Ability.levelUp (cost : ActivationCost) : Ability α :=
  .text (.activated cost {instructions := [.putCounters .source (.named "level") 1]} .asSorcery)

/-- CR 702.107a. Outlast adds a tap of the source to its stated price. -/
def Ability.outlast (cost : ActivationCost) : Ability α :=
  .text (.activated {cost with tapSource := true}
    {instructions := [.putCounters .source .plusOne 1]} .asSorcery)

end Qedh
