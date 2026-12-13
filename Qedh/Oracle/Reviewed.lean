import Qedh.Oracle.Catalog

namespace Qedh.Oracle

def reviewedAbilities (program : List (Ability Cards.Text)) (count : Nat)
    (fallback : List AbilitySlot) : List AbilitySlot :=
  if program.length == count then program.map .translated else fallback

def reviewedAbility (program : List (Ability Cards.Text)) (index : Nat)
    (fallback : AbilitySlot) : AbilitySlot :=
  (program[index]?.map .translated).getD fallback

end Qedh.Oracle
