import Qedh.Rules.CR113Abilities
import Qedh.Rules.CR202ManaCost

namespace Qedh

/-- CR 702.27a, 702.33a–c, 702.166a. Bargain is the same kind of locked
zone component as other sacrifices, with a choice among the three qualities. -/
def SpellAddition.price : SpellAddition → SpellAdditionPrice
  | .kicker _ price _ | .buyback _ price => price
  | .bargain _ => {moves := [.choose .sacrifice
      (.either (.hasType .artifact) (.either (.hasType .enchantment) .isToken))]}
  | .conspire _ => {taps := [{objects := .hasType .creature, count := .exactly 2, sharesColorWithSource := true}]}
  | .teamwork _ power => {taps := [{objects := .hasType .creature, minimumPower := some power}]}

/-- CR 702.78a–b. Each stack trigger tests its own additional cost. -/
def Ability.conspire (id : Nat) : List (Ability α) :=
  let paid : RuleCondition [] := .atLeast (.spellAdditionCount (.specific (.conspire id))) (.constant 1)
  let copy : AbilityBody := {instructions := [.copyTriggeringSpell (.constant 1) true]}
  [.text (.castAddition (.conspire id)),
   .text (.scoped (.only [.stack]) (.triggered .selfCasts copy paid))]

def Object.castAdditionAbilities [DecidableEq α] (spell : Object α) (book : Rulebook α) :
    List (Nat × SpellAddition) :=
  if spell.zone != .stack then [] else
  spell.values.face.abilities.zipIdx.filterMap fun (ability, i) => do
    let .castAddition cost ← spell.activeText? book ability | none
    return (i, cost)

/-- CR 601.2b. Link every election to its own ability on this spell.
Traverse the printed declarations to give each locked component a stable
index regardless of the order in which the player announced the costs. -/
def Object.bindSpellAdditions? [DecidableEq α] (spell : Object α) (book : Rulebook α)
    (choices : List SpellAdditionChoice) : Option (List (Nat × SpellAddition × List SymbolPayment)) := do
  if choices.isEmpty then return []
  let abilities := spell.castAdditionAbilities book
  for choice in choices do
    guard ((abilities.filter (fun entry => entry.2.key == choice.key)).length == 1)
  let parts ← abilities.mapM fun (i, addition) => do
    let selected := choices.filter (·.key == addition.key)
    guard (addition.repeatable || selected.length ≤ 1)
    return selected.map fun choice => (i, addition, choice.symbols)
  return parts.flatten

/-- CR 118.13a, 601.2b. The play helper can fill missing symbol decisions
for a selected additional cost just as it does for the ordinary mana cost. -/
def Object.spellAdditionSymbolChoices [DecidableEq α] (spell : Object α) (book : Rulebook α)
    (choices : CostChoices) : List CostChoices :=
  if choices.spellAdditions.isEmpty then [choices] else Id.run do
    let abilities := spell.castAdditionAbilities book
    let alternatives := choices.spellAdditions.foldr (init := [[]]) fun chosen rest =>
      match abilities.find? (fun entry => entry.2.key == chosen.key) with
      | none => []
      | some (_, addition) =>
        (completeSymbolPayments choices.x addition.price.resources.mana.symbols chosen.symbols).flatMap
          fun symbols => rest.map ({chosen with symbols} :: ·)
    return alternatives.map fun spellAdditions => {choices with spellAdditions}

/-- CR 702.27a. Replace the ordinary move to the graveyard at the end of
successful resolution. The currently applicable ability must have been paid. -/
def Object.resolvedSpellDestination [DecidableEq α] (spell : Object α) (book : Rulebook α)
    (resolved : Bool) : Place :=
  if resolved && (spell.castAdditionAbilities book).any (fun entry =>
    match entry.2 with
    | .buyback id _ => decide (0 < (SpellAdditionCount.specific (.buyback id)).eval spell.card.spellAdditions)
    | _ => false) then .hand
  else .graveyard

end Qedh
