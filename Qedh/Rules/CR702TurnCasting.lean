import Qedh.Model

namespace Qedh

/-- CR 702.137a. Spectacle offers a stack alternative price after an
opponent loses life this turn. -/
def Ability.spectacle (cost : ResourcePrice) : Ability α := .stackAlternative (.spectacle cost)

/-- CR 702.76a. Prowl offers a stack alternative price after qualifying
combat damage this turn. -/
def Ability.prowl (cost : ResourcePrice) : Ability α := .stackAlternative (.prowl cost)

/-- CR 702.117a. In a duel the caster's own earlier spell enables surge. -/
def Ability.surge (cost : ResourcePrice) : Ability α := .stackAlternative (.surge cost)

/-- CR 702.76a, 702.117a and 702.137a. Compare the proposed spell's creature types
with the source types recorded when combat damage was dealt. -/
def StackCastAlternative.turnRequirementsMet (permission : StackCastAlternative) (s : State α)
    (actor : Player) (spell : Object α) : Bool :=
  match permission with
  | .spectacle _ => s.turnActivity.lifeLost actor.opponent > 0
  | .prowl _ => spell.values.face.subtypes.any fun t =>
    t.family? == some .creature && (s.turnActivity.combatDamageTypes actor).contains t
  | .surge _ => s.spellsCastThisTurn actor > 0
  | .webSlinging _ | .sneak _ => true

end Qedh
