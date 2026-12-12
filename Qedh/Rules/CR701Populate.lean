import Qedh.Abilities

namespace Qedh

/-- CR 701.36a–b. The selected creature token supplies the new token's copiable
values. With an empty selection the copy instruction has no original. -/
def Instruction.populate (who : SinglePlayer slots := .controller) : Instruction slots :=
  let creatureToken := ObjectFilter.both (.hasType .creature) .isToken
  let selected : ObjectOperand (.objectsResult :: slots) := .onlyMember .boundObjects
  .withSelection (.controlledBy who creatureToken) (.chooseOne who)
    (.createTokenCopyOf (.one (.controllerOfObject selected)) selected 1)

end Qedh
