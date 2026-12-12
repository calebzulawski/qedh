import Qedh.Abilities

namespace Qedh

/-- CR 701.46a. Test the source's counters when the instruction resolves. -/
def Instruction.adapt (amount : NumberExpr slots) : Instruction slots :=
  .ifCondition (.matches .source (.both (.inZone .battlefield) (.neg (.hasCounter .plusOne))))
    (.putCountersBy .source .plusOne amount)

end Qedh
