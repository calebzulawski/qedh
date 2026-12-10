import Qedh.Rules.CR113Abilities

namespace Qedh

/-- CR 605.1b. The event causing a triggered ability to trigger. -/
inductive ManaTriggerCause
  | activatesManaAbility | resolvesActivatedManaAbility | manaAdded | other
  deriving DecidableEq, Repr

/-- CR 605.1. Intrinsic properties of the cost and effect, including any
self-replacement. External replacements and the current mana yield do not
participate in classification. -/
structure ManaAbilityProperties where
  requiresTarget : Bool
  couldAddMana : Bool
  movesCardToOrFromLibrary : Bool := false
  cause : ManaTriggerCause := .other
  deriving DecidableEq, Repr

def AbilityCategory.isManaAbility (category : AbilityCategory) (loyalty : Bool) (p : ManaAbilityProperties) : Bool :=
  !p.requiresTarget && p.couldAddMana && match category with
    | .activated => !loyalty && !p.movesCardToOrFromLibrary
    | .triggered => p.cause != .other
    | .spell | .staticAbility => false

/-- Read the ability kind and the printed loyalty symbol from the declaration. -/
def AbilityText.isManaAbility (text : AbilityText) (p : ManaAbilityProperties) : Bool :=
  text.category.isManaAbility text.loyaltySymbol?.isSome p

theorem AbilityCategory.activated_mana_iff (p : ManaAbilityProperties) (loyalty : Bool) :
    AbilityCategory.activated.isManaAbility loyalty p = true ↔
      p.requiresTarget = false ∧ p.couldAddMana = true ∧ loyalty = false ∧ p.movesCardToOrFromLibrary = false := by
  simp [isManaAbility, and_assoc]

theorem AbilityCategory.triggered_mana_iff (p : ManaAbilityProperties) (loyalty : Bool) :
    AbilityCategory.triggered.isManaAbility loyalty p = true ↔
      p.requiresTarget = false ∧ p.couldAddMana = true ∧ p.cause ≠ .other := by
  simp [isManaAbility, and_assoc]

theorem AbilityCategory.targeted_never_mana (cat : AbilityCategory) (loyalty : Bool)
    (p : ManaAbilityProperties) (targeted : p.requiresTarget = true) :
    cat.isManaAbility loyalty p = false := by simp [isManaAbility, targeted]

theorem AbilityCategory.no_mana_output (cat : AbilityCategory) (loyalty : Bool)
    (p : ManaAbilityProperties) (noMana : p.couldAddMana = false) :
    cat.isManaAbility loyalty p = false := by simp [isManaAbility, noMana]

theorem AbilityText.spell_never_mana (text : AbilityText) (spell : text.category = .spell)
    (p : ManaAbilityProperties) : text.isManaAbility p = false := by
  simp [AbilityText.isManaAbility, spell, AbilityCategory.isManaAbility]

end Qedh
