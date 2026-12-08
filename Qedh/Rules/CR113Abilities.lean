import Qedh.Rules.CR303Enchantments
import Qedh.Rules.CR700Modes

namespace Qedh

inductive AbilityCategory | spell | activated | triggered | staticAbility
  deriving DecidableEq, Repr

def AbilityText.category : AbilityText → AbilityCategory
  | .scoped _ text => text.category
  | .spell _ | .modalSpell _ => .spell
  | .activated .. | .modalActivated .. => .activated
  | .triggered .. | .modalTriggered .. => .triggered
  | .staticRules _ | .specialAction _ => .staticAbility

/-- CR 209.2, 606.2. Identify the symbol in the cost even when the ability is inactive. -/
def AbilityText.loyaltySymbol? : AbilityText → Option LoyaltySymbol
  | .activated cost _ _ | .modalActivated cost _ _ => cost.loyalty
  | .scoped _ text => text.loyaltySymbol?
  | _ => none

def Ability.loyaltySymbol? [DecidableEq α] (book : Rulebook α) (a : Ability α) : Option LoyaltySymbol :=
  (a.text? book).bind AbilityText.loyaltySymbol?

/-- CR 113.3. Each modeled ability has a category independently of where it functions. -/
def Ability.category [DecidableEq α] (book : Rulebook α) : Ability α → AbilityCategory
  | .text definition => definition.category
  | .named key => (book.lookup key).category
  | .crew _ | .attachmentActivation .. | .tapForMana .. | .tapForCircledColors _ => .activated
  | .keyword (.afflict _) | .keyword (.bushido _) | .keyword .persist | .keyword .undying => .triggered
  | .continuous .. | .enchant _ | .rejectsAttachment _ | .forbidsAttachment .. | .bearerBonus .. | .bearerGrants .. | .defineStats .. | .chooseEntryForm .. | .chooseOpponentAsEnters | .circleColors _ | .keyword _ | .blockAllowance _ | .combatRestriction _ | .combatRequirement _ | .combatCost _ | .opening _ | .counterLimit .. | .deckLimit _ => .staticAbility

def AbilityScope.includes (scope : AbilityScope) (location : AbilityLocation) : Bool :=
  let inZones := fun (zs : List ZoneKind) => match location with
    | .zone z => zs.contains z
    | .beforeGame | .outsideGame => false
  match scope with
  | .only zs => inZones zs
  | .except zs => !inZones zs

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
  | .specialAction _ => .hand
  | .activated _ body _ => match body.instructions.head? with
    | some (.returnSourceToBattlefield z _) => z
    | _ => usual
  | _ => usual

def Object.activeText? [DecidableEq α] (o : Object α) (book : Rulebook α) (a : Ability α)
    (ordinaryZone := o.values.face.abilityZone o.card.kind) : Option AbilityText :=
  (a.text? book).bind fun raw =>
    raw.atLocation (.zone o.zone.kind) (o.zone.kind == raw.ordinaryZone ordinaryZone)

/-- CR 700.2c/h. Selected paragraphs determine both the target schema and the
mandatory mode costs. Each body keeps its local target numbering. -/
structure SelectedSpell where
  bodies : List AbilityBody := []
  costs : List CostOccurrence := []
  deriving DecidableEq, Repr

private def Face.stackText? [DecidableEq α] (face : Face α) (book : Rulebook α) (a : Ability α) :=
  (a.text? book).bind fun raw => raw.atLocation (.zone .stack) (face.abilityZone .card == .stack)

def Face.modeAnnouncements [DecidableEq α] (face : Face α) (book : Rulebook α) : List ModeChoices :=
  face.abilities.foldr (init := [[]]) fun a tails =>
    match face.stackText? book a with
    | some (.modalSpell m) => m.selections.flatMap fun group => tails.map (group :: ·)
    | _ => tails

def Face.selectedSpell? [DecidableEq α] (face : Face α) (book : Rulebook α) (source : Ref)
    (choices : ModeChoices) : Option SelectedSpell := do
  let mut remaining := choices
  let mut selected : SelectedSpell := {bodies := if face.isAura then [{targetSlots := [face.enchantSlot]}] else []}
  for (ability,index) in face.abilities.zipIdx do
    match face.stackText? book ability with
    | some (.spell body) => selected := {selected with bodies := selected.bodies ++ [body]}
    | some (.modalSpell modal) =>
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

def Face.spellBodies [DecidableEq α] (face : Face α) (book : Rulebook α) (modes : ModeChoices := []) : List AbilityBody :=
  ((face.selectedSpell? book ⟨0,0⟩ modes).map SelectedSpell.bodies).getD []

def Object.selectedSpell? [DecidableEq α] (o : Object α) (book : Rulebook α) : Option SelectedSpell :=
  o.values.face.selectedSpell? book o.ref o.card.chosenModes

/-- CR 113.6g. A spell's own counter/copy prohibition functions on the stack.
The spell can still be chosen as a target. -/
def Object.protectsSpell [DecidableEq α] (o : Object α) (book : Rulebook α) (restriction : Prohibition) : Bool :=
  o.zone == .stack && o.values.face.abilities.any fun a => match o.activeText? book a .stack with
    | some (.staticRules rules) => rules.prohibitions.contains restriction
    | _ => false

end Qedh
