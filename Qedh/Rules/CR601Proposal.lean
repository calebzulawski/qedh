import Qedh.Rules.CR601Divisions
import Qedh.Rules.CR118Costs
import Qedh.Rules.CR106Mana
import Qedh.Rules.CR605ManaAbilities
import Qedh.Rules.CR400Zones

namespace Qedh

variable {α : Type} [DecidableEq α]

def extraCastPermission (v : Situation α) (book : Rulebook α) (spell : Object α) (proposed : ProposedSpell α := ⟨v.board, spell⟩) : Bool :=
  v.hasAbilityRule book fun src text => text.grantsCast v src spell proposed

abbrev OrdinaryCast (v : Situation α) (o : Object α) : Prop :=
  o.zone = .hand v.actor ∧ NormalCastTiming v o

def spellType (f : Face α) : Bool :=
  !f.types.contains .land && (f.isPermanentSpell || f.types.contains .instant || f.types.contains .sorcery)

def spellTargetCounts? (v : Situation α) (book : Rulebook α) (spell : Object α)
    (chosen : List Target) : Option (List Nat) := do
  let text ← spell.selectedSpell? book
  let ctx := {v.game.targetContext with board := v.board, proposedController := some v.actor}
  let counts ← (TargetSchema.ofBodies text.bodies).checkedCounts? ctx (.spell spell.ref) chosen spell.card.targetCounts
  guard (divisionsFit v.game (.spell spell) text.bodies counts spell.card.divisions)
  return counts

def targetsFit (v : Situation α) (book : Rulebook α) (spell : Object α)
    (chosen : List Target) : Bool :=
  (spellTargetCounts? v book spell chosen).isSome

/-- CR 118.6, 601.2e–h. A proposal can be well formed even when it
cannot be completed because the announced price is unpayable. -/
inductive CastStage | proposal | funded
  deriving DecidableEq, Repr

abbrev AnnouncedChoices (v : Situation α) (book : Rulebook α) (o : Object α)
    (ts : List Target) (price : CastPrice := .printed) (choices : AnnouncementChoices := {}) (stage := CastStage.funded) (spending := ManaSpending.asProduced) : Prop :=
  let payment := { v with game.window := .manaPayment v.actor }
  choices.tappedForCost.isEmpty = true ∧ (spellType o.values.face && v.board.allowsLegendarySpell v.actor o.values.face) = true ∧ targetsFit v book o ts = true ∧
    match stage with
    | .proposal =>
      -- A placeholder base checks choices even if the card has no mana cost.
      (v.spellCost? book o price choices.toCostChoices spending (proposalOnly := true)).isSome = true
    | .funded => Present (v.fundableSpellMana? book o price choices.toCostChoices spending)
        (fun c => CanFund c (v.game.mana v.actor) (fundingSources payment book))

private def Situation.grant? [DecidableEq α] (v : Situation α) (book : Rulebook α) (source : Ref)
    (ability index : Nat) : Option (Object α × CastPermission) := do
  let o ← v.board.lookup source
  let entry ← o.values.face.abilities[ability]?
  let some (.staticRules text) := o.activeText? book entry | none
  return (o, ← text.castPermissions[index]?)

def Situation.castMethods [DecidableEq α] (v : Situation α) (book : Rulebook α) : List CastMethod :=
  [.ordinary,.plotted] ++ v.board.flatMap fun source =>
    source.values.face.abilities.zipIdx.flatMap fun (ability, i) => match source.activeText? book ability with
    | some (.staticRules text) => text.castPermissions.zipIdx.map fun (g,j) => .granted source.ref i j g.price g.spending
    | _ => []

/-- CR 702.170d. The designation and turn survive losing the plot ability in exile. -/
def CastMethod.Permitted (method : CastMethod) (v : Situation α) (book : Rulebook α) (o : Object α) (proposed : ProposedSpell α := ⟨v.board, o⟩) : Prop :=
  match method with
  | .ordinary => OrdinaryCast v o ∨ extraCastPermission v book o proposed = true
  | .granted source ability index price spending =>
    (v.grant? book source ability index).any (fun (giver,grant) =>
      grant.price == price && grant.spending == spending && grant.condition.eval v giver o (proposed := proposed) && grant.timing.allows v o) = true
  | .plotted => o.zone = .exile ∧ o.card.owner = v.actor ∧ MainTiming v ∧
      o.card.plottedOn.any (· < v.game.turn) = true

instance (method : CastMethod) (v : Situation α) (book : Rulebook α) (o : Object α) (proposed : ProposedSpell α) :
    Decidable (method.Permitted v book o proposed) := by cases method <;> unfold CastMethod.Permitted <;> infer_instance

def Castable (v : Situation α) (book : Rulebook α) (o : Object α) (ts : List Target)
    (method : CastMethod := .ordinary) (choices : AnnouncementChoices := {}) (stage := CastStage.funded) (modes : ModeChoices := []) : Prop :=
  let announced := v.announce o.ref ts (.byAction method) choices.x (modes := modes) (targetCounts := choices.targetCounts) (divisions := choices.divisions)
  Present (announced.proposedSpell? o.ref) fun proposed =>
    method.Permitted v book o proposed ∧ AnnouncedChoices announced book proposed.spell ts method.price choices stage method.spending

instance (v : Situation α) (book : Rulebook α) (o : Object α) (ts : List Target) (method : CastMethod) (choices : AnnouncementChoices) (stage : CastStage) (modes : ModeChoices) :
    Decidable (Castable v book o ts method choices stage modes) := by cases stage <;> unfold Castable <;> infer_instance

end Qedh
