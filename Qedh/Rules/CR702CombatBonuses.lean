import Qedh.Model

namespace Qedh

/-- CR 702.68a–b. Unblocked attack occurrences are created by the blocker
declaration. Each frenzy trigger gives its own bonus until cleanup. -/
def Ability.frenzy (amount : Nat) : Ability α :=
  .text (.triggered (.blocking {kinds := [.attacksUnblocked], creature := .thisObject})
    {instructions := [.untilEndOfTurn .source (.stats ⟨amount,0⟩)]})

end Qedh
