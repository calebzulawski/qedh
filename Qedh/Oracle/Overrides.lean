import Qedh.Oracle.Catalog

namespace Qedh.Oracle.Overrides

/-- Thragtusk's leave trigger observes any destination under CR 603.6c. -/
def thragtuskLeaves : Ability Cards.Text :=
  .text (.triggered (.selfLeaves none .any) {instructions := [
    .createTokens .controller
      {subtypes := [.classified .creature "Beast"], colors := [.green], stats := some ⟨3,3⟩} 1]})

end Qedh.Oracle.Overrides
