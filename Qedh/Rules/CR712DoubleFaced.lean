import Qedh.Model

namespace Qedh

/-- Resolve the physical nonmodal back, independent of the derived face.
A token needs its own two faces, even when its name matches a card. -/
def Rulebook.physicalBack? (book : Rulebook α) (card : Card α) : Option (Face α) :=
  card.transformingBack <|> if card.kind == .card then do
    let pair ← book.oracleCardFaces.find? fun pair =>
      pair.layout == .transformingDoubleFaced && pair.front.name == card.printed.name
    return pair.alternative
  else none

/-- CR 712.6b. This casting path uses a physical nonmodal card. -/
def Rulebook.transformingBack? (book : Rulebook α) (card : Card α) : Option (Face α) := do
  guard (card.kind == .card)
  book.physicalBack? card

end Qedh
