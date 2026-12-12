import Qedh.Abilities

namespace Qedh

/-- CR 701.16a. A Clue is created through the ordinary token procedure. -/
def Instruction.investigate (who : PlayerSelection slots := .controller) : Instruction slots :=
  .createNamedTokens who (.predefined .clue) 1

end Qedh
