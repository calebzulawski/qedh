import Qedh.Model

namespace Qedh

/-- CR 712.6b. Only a physical card with a registered nonmodal back can be cast transformed. -/
def Rulebook.transformingBack? (book : Rulebook α) (card : Card α) : Option (Face α) := do
  guard (card.kind == .card)
  let pair ← book.oracleCardFaces.find? fun pair =>
    pair.layout == .transformingDoubleFaced && pair.front.name == card.printed.name
  return pair.alternative

end Qedh
