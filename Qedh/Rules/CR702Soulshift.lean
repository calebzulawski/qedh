import Qedh.Model

namespace Qedh

/-- CR 702.46a–b. Choose the graveyard target when the trigger is stacked.
Whether to return it is a decision during resolution of this occurrence. -/
def Ability.soulshift (amount : Nat) : Ability α :=
  let spirit := ObjectFilter.both .isCard
    (.both (.subtype (.classified .creature "Spirit")) (.manaValueAtMost amount))
  let slot := TargetSlot.oneObject (.inPrivateZone .graveyard .controller spirit)
  .text (.triggered .selfDies (AbilityBody.withTarget slot fun target =>
    [.withSelection (.target target) (.optionalOne .controller) (.returnToHand (.bound .boundObjects))]))

end Qedh
