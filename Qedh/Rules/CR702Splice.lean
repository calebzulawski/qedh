import Qedh.Rules.CR113Abilities
import Qedh.Rules.CR202ManaCost

namespace Qedh

/-- CR 702.47a–b. Check each chosen occurrence in the caster's hand
against the spell's qualities. Each physical card can contribute once. -/
def Object.bindSplices? [DecidableEq α] (spell : Object α) (board : Board α)
    (book : Rulebook α) (caster : Player) (choices : List SpliceChoice) : Option (List (SplicedText α)) := do
  guard (decide (choices.map SpliceChoice.card).Nodup)
  choices.mapM fun choice => do
    let o ← board.lookup choice.card
    guard (o.zone == .hand caster && o.card.kind == .card)
    let ability ← o.values.face.abilities[choice.ability]?
    let .splice quality price ← o.activeText? book ability | none
    guard (quality.matchesCharacteristics spell.values.face spell.manaValue)
    return ⟨choice,price,o.values.face.abilities⟩

/-- CR 601.2b. Fill ambiguous mana symbols on each revealed card's price
at the same stage as the spell's other mana choices. -/
def Object.spliceSymbolChoices (spell : Object α) (choices : CostChoices) : List CostChoices :=
  let options := spell.card.splices.foldr (init := [[]]) fun splice tails =>
    (completeSymbolPayments choices.x splice.price.resources.mana.symbols splice.choice.symbols).flatMap
      fun symbols => tails.map ({splice.choice with symbols} :: ·)
  options.map fun splices => {choices with splices}

end Qedh
