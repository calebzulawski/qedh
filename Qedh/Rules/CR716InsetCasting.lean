import Qedh.Model

namespace Qedh

/-- CR 716.2, 721.2, 723.2. The registered inset travels with the card. -/
def Rulebook.withInset (book : Rulebook α) (card : Card α) : Card α :=
  if card.inset.isSome || card.splitRight.isSome then card else
    let inset := book.oracleCardFaces.findSome? fun pair => do
      guard (pair.front.rulesName == card.printed.rulesName)
      let kind ← pair.layout.insetKind?
      return ⟨kind, pair.alternative⟩
    {card with inset}

@[simp] theorem Rulebook.withInset_place (book : Rulebook α) (card : Card α) :
    (book.withInset card).place = card.place := by
  unfold Rulebook.withInset
  split <;> rfl

/-- CR 716.3, 721.3, 723.3. Only Adventure and Omen can be selected
when casting the original card or a copy that retains its inset. -/
def Card.castableInset? (card : Card α) : Option (InsetFace α) :=
  card.inset.filter fun inset => inset.kind != .preparation &&
    inset.face.types.any [CardType.instant, .sorcery].contains

end Qedh
