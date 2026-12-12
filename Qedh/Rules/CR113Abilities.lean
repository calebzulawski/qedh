import Qedh.Rules.CR113AbilityScope
import Qedh.Rules.CR303Enchantments
import Qedh.Rules.CR700Modes
import Qedh.Rules.CR702TimeCounters

namespace Qedh

/-- CR 702.62b. The current exiled card qualifies regardless of how it got there. -/
def Object.isSuspended [DecidableEq α] (o : Object α) (book : Rulebook α) : Bool :=
  o.card.kind == .card && o.zone == .exile && o.card.counters.contains .time &&
    o.values.face.abilities.any fun a => (a.text? book).any AbilityText.hasSuspend

inductive AbilityCategory | spell | activated | triggered | staticAbility
  deriving DecidableEq, Repr

def AbilityText.category : AbilityText → AbilityCategory
  | .scoped _ text => text.category
  | .spell _ | .spellIfPaid .. | .modalSpell _ | .modalSpellIfPaid .. => .spell
  | .activated .. | .modalActivated .. => .activated
  | .triggered .. | .modalTriggered .. => .triggered
  | .staticRules _ | .castAddition _ | .splice .. | .specialAction _ => .staticAbility

/-- CR 209.2, 606.2. Identify the symbol in the cost even when the ability is inactive. -/
def AbilityText.loyaltySymbol? : AbilityText → Option LoyaltySymbol
  | .activated cost _ _ | .modalActivated cost _ _ => cost.loyalty
  | .scoped _ text => text.loyaltySymbol?
  | _ => none

def Ability.loyaltySymbol? [DecidableEq α] (book : Rulebook α) (a : Ability α) : Option LoyaltySymbol :=
  (a.text? book).bind AbilityText.loyaltySymbol?

/-- CR 113.3. Each modeled ability has a category independently of where it functions. -/
def Ability.category [DecidableEq α] (book : Rulebook α) : Ability α → AbilityCategory
  | .text definition _ | .linked _ definition => definition.category
  | .named key _ => (book.lookup key).category
  | .crew _ | .attachmentActivation .. | .tapForMana .. | .tapForCircledColors _ | .cycling .. => .activated
  | .keyword (.afflict _) | .keyword (.bushido _) | .keyword .persist | .keyword .undying => .triggered
  | .keyword .storm | .keyword .gravestorm | .keyword .prowess | .keyword .exalted => .triggered
  | .graveyardCast .. | .stackAlternative .. => .staticAbility
  | .continuous .. | .enchant _ | .rejectsAttachment _ | .forbidsAttachment .. | .bearerBonus .. | .bearerGrants .. | .protectsPlayer .. | .defines .. | .chooseEntryForm .. | .chooseOpponentAsEnters | .circleColors _ | .keyword _ | .blockAllowance _ | .combatRestriction _ | .combatRequirement _ | .combatCost _ | .opening _ | .exileInsteadOfGraveyard _ | .counterLimit .. | .deckLimit _ => .staticAbility

/-- CR 113.6b/c. A stated scope replaces the ordinary location of this ability.
Nested explicit restrictions must all hold. Inspection of the printed text is separate. -/
def AbilityText.atLocation (location : AbilityLocation) (normallyActive : Bool) : AbilityText → Option AbilityText
  | .scoped scope text => if scope.includes location then text.atLocation location true else none
  | text => if normallyActive then some text else none

/-- CR 113.6 and 113.6p. Determine the default from the source's current characteristics. -/
def Face.abilityZone (f : Face α) (kind : ObjectKind) : ZoneKind :=
  if kind == .emblem || f.types.any [CardType.plane, .vanguard, .scheme, .conspiracy].contains then .command
  else if f.types.any [CardType.instant, .sorcery].contains then .stack
  else .battlefield

/-- CR 113.6m. A leading instruction that explicitly moves the source out of a
zone supplies the activation zone. The modeled activation costs do not move the
source there. A multi-instruction cost or a delayed trigger needs its own analysis. -/
def AbilityText.ordinaryZone (usual : ZoneKind) : AbilityText → ZoneKind
  | .specialAction _ | .splice .. => .hand
  | .castAddition _ => .stack
  | .activated _ body _ => match body.instructions.head? with
    | some (.returnSourceToBattlefield z _) => z
    | _ => usual
  | _ => usual

def Object.activeText? [DecidableEq α] (o : Object α) (book : Rulebook α) (a : Ability α)
    (ordinaryZone := o.values.face.abilityZone o.card.kind) : Option AbilityText :=
  (a.text? book).bind fun raw =>
    raw.atLocation (.zone o.zone.kind) (o.zone.kind == raw.ordinaryZone ordinaryZone)

/-- CR 604.6 and 113.6e–f. Away from its usual location only clauses about
playing this very card can supply a permission or restriction. An explicit
zone restriction still governs the entire declaration. -/
inductive PlayRuleScope | ordinary | thisCard
  deriving DecidableEq, Repr

def CastCondition.requiresThisCard : CastCondition → Bool
  | .sameObject => true
  | .both left right => left.requiresThisCard || right.requiresThisCard
  | _ => false

/-- For a self-permission the source and the prospective spell are the same
card. A positive zone clause on either operand specifies an origin. -/
def CastCondition.specifiesOrigin : CastCondition → Bool
  | .inZone .. => true
  | .both left right => left.specifiesOrigin || right.specifiesOrigin
  | _ => false

def PlayRuleScope.admits (scope : PlayRuleScope) (onlySelf : Bool) : Bool :=
  scope == .ordinary || onlySelf

def Object.playRules? [DecidableEq α] (o : Object α) (book : Rulebook α) (a : Ability α) :
    Option (StaticRules × PlayRuleScope) := do
  let text ← a.text? book
  let loc := AbilityLocation.zone o.zone.kind
  let usual := o.zone.kind == text.ordinaryZone (o.values.face.abilityZone o.card.kind)
  if let some (.staticRules rules) := text.atLocation loc usual then return (rules,.ordinary)
  let .staticRules rules ← text.atLocation loc true | none
  return (rules,.thisCard)

/-- CR 700.2c/h. Selected paragraphs determine both the target schema and the
mandatory mode costs. Each body keeps its local target numbering. -/
structure SelectedSpell where
  bodies : List AbilityBody := []
  costs : List CostOccurrence := []
  deriving DecidableEq, Repr

private def Face.stackText? [DecidableEq α] (face : Face α) (book : Rulebook α) (a : Ability α) :=
  (a.text? book).bind fun raw => raw.atLocation (.zone .stack) (face.abilityZone .card == .stack)

private def AbilityText.announcedModal? (text : AbilityText) (additions : List SpellAdditionChoice) :
    Option ModalAbility :=
  match text with
  | .modalSpell m => some m
  | .modalSpellIfPaid m test limit => some (if test.holds additions then {m with limit} else m)
  | _ => none

def Face.modeAnnouncements [DecidableEq α] (face : Face α) (book : Rulebook α)
    (additions : List SpellAdditionChoice := []) : List ModeChoices :=
  face.abilities.foldr (init := [[]]) fun a tails =>
    match (face.stackText? book a).bind (·.announcedModal? additions) with
    | some m => m.selections.flatMap fun group => tails.map (group :: ·)
    | none => tails

def Face.selectedSpell? [DecidableEq α] (face : Face α) (book : Rulebook α) (source : Ref)
    (choices : ModeChoices) (additions : List SpellAdditionChoice := []) : Option SelectedSpell := do
  let mut remaining := choices
  let mut selected : SelectedSpell := {bodies := if face.isAura then [{targetSlots := [face.enchantSlot]}] else []}
  for (ability,index) in face.abilities.zipIdx do
    match face.stackText? book ability with
    | some (.spell body) => selected := {selected with bodies := selected.bodies ++ [body]}
    | some (.spellIfPaid test body) =>
      if test.holds additions then selected := {selected with bodies := selected.bodies ++ [body]}
    | some text =>
      let some modal := text.announcedModal? additions | continue
      let group :: rest := remaining | none
      remaining := rest
      let entries ← modal.select? group
      for (i, mode) in entries do
        selected := {selected with bodies := selected.bodies ++ [mode.body]}
        if let some price := mode.additionalCost then
          selected := {selected with costs := selected.costs ++ [⟨⟨source,index,i⟩,.additional price⟩]}
    | _ => pure ()
  guard remaining.isEmpty
  return selected

def Face.spellBodies [DecidableEq α] (face : Face α) (book : Rulebook α) (modes : ModeChoices := [])
    (additions : List SpellAdditionChoice := []) : List AbilityBody :=
  ((face.selectedSpell? book ⟨0,0⟩ modes additions).map SelectedSpell.bodies).getD []

def Object.selectedSpell? [DecidableEq α] (o : Object α) (book : Rulebook α) : Option SelectedSpell :=
  o.values.face.selectedSpell? book o.ref o.card.chosenModes o.card.spellAdditions

/-- CR 113.6g. A spell's own counter/copy prohibition functions on the stack.
The spell can still be chosen as a target. -/
def Object.protectsSpell [DecidableEq α] (o : Object α) (book : Rulebook α) (restriction : Prohibition) : Bool :=
  o.zone == .stack && o.values.face.abilities.any fun a => match o.activeText? book a .stack with
    | some (.staticRules rules) => rules.prohibitions.contains restriction
    | _ => false

end Qedh
