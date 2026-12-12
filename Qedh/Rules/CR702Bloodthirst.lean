import Qedh.Abilities

namespace Qedh

/-- CR 702.54. Each occurrence reads the damage received by the entering
permanent's opponents and contributes its own entry placement. -/
def Ability.bloodthirst (quantity : EntryDamageQuantity) : Ability α :=
  .text (.staticRules {entersWithDamage := [⟨.plusOne,.opponents,quantity⟩]})

end Qedh
