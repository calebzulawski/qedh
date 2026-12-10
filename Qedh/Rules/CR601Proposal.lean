import Qedh.Rules.CR601Divisions
import Qedh.Rules.CR118Costs
import Qedh.Rules.CR106Mana
import Qedh.Rules.CR605ManaAbilities
import Qedh.Rules.CR400Zones
import Qedh.Rules.CR106Payment
import Qedh.Rules.CR611Durations

namespace Qedh

variable {α : Type} [DecidableEq α]

/-- CR 604.6. An independent grant with the ordinary price can open a zone for
a card's own casting method. A grant tied to a special window keeps that limit. -/
def Situation.hasCastOrigin [DecidableEq α] (v : Situation α) (book : Rulebook α)
    (spell : Object α) (proposed : ProposedSpell α) : Bool :=
  v.hasPlayRule book fun source rules scope link => rules.castPermissions.any fun grant =>
    -- Only a clause that can open the zone on its own contributes an origin.
    grant.availableFrom scope v.actor spell && grant.price == .printed &&
    grant.condition.test v source spell proposed link &&
    (grant.timing == .normal || grant.timing.allows v spell)

/-- CR 604.6, 609.4. A timing permission applies to a proposed spell without
changing its characteristics. Its caller supplies the legal origin and price. -/
def Situation.asThoughFlash [DecidableEq α] (v : Situation α) (book : Rulebook α)
    (spell : Object α) (proposed : ProposedSpell α) : Bool :=
  decide (HasPriority v) && v.hasPlayRule book fun source rules scope link =>
    let applies := fun (condition : CastCondition) => scope.admits condition.requiresThisCard &&
      condition.test v source spell proposed link
    rules.castAsThoughFlash.any applies || rules.castPermissions.any fun grant =>
      -- “You may cast this card any time you could cast an instant” also
      -- works in a zone opened by another effect. Keep paid or zone-specific
      -- timing attached to the permission that supplies it.
      grant.timing == .withPriority && grant.price == .printed && grant.spending == .asProduced &&
      grant.condition.requiresThisCard && !grant.condition.specifiesOrigin && applies grant.condition

def extraCastPermission (v : Situation α) (book : Rulebook α) (spell : Object α) (proposed : ProposedSpell α := ⟨v.board, spell⟩) : Bool :=
  let flashTiming := fun () => v.asThoughFlash book spell proposed
  (spell.zone == .hand v.actor && flashTiming ()) || v.hasPlayRule book fun src text scope link =>
    text.grantsCast v src spell proposed link scope flashTiming (fun () => v.hasCastOrigin book spell proposed)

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

/-- CR 601.2f–g. The same locked position starts both the legality search
and the committed payment, including triggers caused by announcing the spell. -/
def Situation.lockSpell (v : Situation α) (book : Rulebook α) (spell : Object α)
    (declared : CostDeclaration) (counts : List Nat) (origin : Option (State α × Ref)) : State α :=
  let moved := match origin with
    | some (before,r) => recordCardDepartures book before v.game [r]
    | none => v.game
  let locked := moved.edit spell.ref fun c => {c with declaredCost := some declared, targetCounts := counts}
  let watched := locked.watchDurations (fun _ => v.board) (.spell spell.ref) spell.ref v.actor
    (spell.values.face.spellBodies book spell.card.chosenModes)
  {watched with window := .manaPayment v.actor}

def CostDeclaration.finishSpellPayment? (d : CostDeclaration) (book : Rulebook α) (s : State α)
    (payer : Player) (spell : Ref) : Option (State α) := do
  let costs ← ZoneCost.bindPayments? d.zoneCosts spell d.choices.zonePayments
  let paid ← payLife? book s payer d.total.life
  payZoneCosts? book paid payer (.spell spell) costs

def Situation.findZoneSpellPayment? (v : Situation α) (book : Rulebook α) (spell : Object α)
    (ts : List Target) (d : CostDeclaration) (origin : Option (State α × Ref)) : Option Payment := do
  let counts ← spellTargetCounts? v book spell ts
  let paying := v.lockSpell book spell d counts origin
  findManaPayment? book paying v.actor d.manaToSpend fun funded =>
    d.finishSpellPayment? book funded v.actor spell.ref

/-- CR 118.6, 601.2e–h. A proposal can be well formed even when it
cannot be completed because the announced price is unpayable. -/
inductive CastStage | proposal | funded
  deriving DecidableEq, Repr

abbrev AnnouncedChoices (v : Situation α) (book : Rulebook α) (o : Object α)
    (ts : List Target) (price : CastPrice := .printed) (choices : AnnouncementChoices := {}) (stage := CastStage.funded)
    (spending := ManaSpending.asProduced) (origin : Option (State α × Ref) := none) : Prop :=
  let payment := { v with game.window := .manaPayment v.actor }
  choices.tappedForCost.isEmpty = true ∧ (spellType o.values.face && v.board.allowsLegendarySpell v.actor o.values.face) = true ∧ targetsFit v book o ts = true ∧
    match stage with
    | .proposal =>
      -- A placeholder base checks choices even if the card has no mana cost.
      (v.spellCost? book o price choices.toCostChoices spending (proposalOnly := true)).isSome = true
    | .funded => Present (v.spellCost? book o price choices.toCostChoices spending) fun d =>
        if d.zoneCosts.isEmpty then
          (payLife? book v.game v.actor d.total.life).isSome = true ∧
          payment.CanPayMana book d.manaToSpend
        else (v.findZoneSpellPayment? book o ts d origin).isSome = true

private def Situation.grant? [DecidableEq α] (v : Situation α) (book : Rulebook α) (source : Ref)
    (ability index : Nat) (spell : Object α) (proposed : ProposedSpell α) : Option (Object α × CastPermission × Option AbilityLink) := do
  let o ← v.board.lookup source
  let entry ← o.values.face.abilities[ability]?
  let (text,scope) ← o.playRules? book entry
  let grant ← text.castPermissions[index]?
  guard (grant.availableFrom scope v.actor spell (fun () => v.hasCastOrigin book spell proposed))
  return (o,grant,entry.link?)

def Situation.castMethods [DecidableEq α] (v : Situation α) (book : Rulebook α) : List CastMethod :=
  [.ordinary,.plotted] ++ v.board.flatMap fun source =>
    source.values.face.abilities.zipIdx.flatMap fun (ability, i) => match source.playRules? book ability with
    | some (text,scope) => text.castPermissions.zipIdx.filterMap fun (g,j) =>
      if scope.admits g.condition.requiresThisCard then some (.granted source.ref i j g.price g.spending) else none
    | _ => []

/-- CR 702.170d. The designation and turn survive losing the plot ability in exile. -/
def CastMethod.Permitted (method : CastMethod) (v : Situation α) (book : Rulebook α) (o : Object α) (proposed : ProposedSpell α := ⟨v.board, o⟩) : Prop :=
  match method with
  | .ordinary => OrdinaryCast v o ∨ extraCastPermission v book o proposed = true
  | .granted source ability index price spending =>
    (v.grant? book source ability index o proposed).any (fun (giver,grant,link) =>
      grant.price == price && grant.spending == spending && grant.condition.eval v giver o (proposed := proposed) (link := link) &&
      grant.timing.allowsWith v o (fun () => v.asThoughFlash book o proposed)) = true
  | .plotted => o.zone = .exile ∧ o.card.owner = v.actor ∧ MainTiming v ∧
      o.card.plottedOn.any (· < v.game.turn) = true

instance (method : CastMethod) (v : Situation α) (book : Rulebook α) (o : Object α) (proposed : ProposedSpell α) :
    Decidable (method.Permitted v book o proposed) := by cases method <;> unfold CastMethod.Permitted <;> infer_instance

def Castable (v : Situation α) (book : Rulebook α) (o : Object α) (ts : List Target)
    (method : CastMethod := .ordinary) (choices : AnnouncementChoices := {}) (stage := CastStage.funded) (modes : ModeChoices := []) : Prop :=
  let announced := v.announce o.ref ts (.byAction method) choices.x (modes := modes) (targetCounts := choices.targetCounts) (divisions := choices.divisions)
  Present (announced.proposedSpell? o.ref) fun proposed =>
    method.Permitted v book o proposed ∧ AnnouncedChoices announced book proposed.spell ts method.price choices stage method.spending (some (v.game,o.ref))

instance (v : Situation α) (book : Rulebook α) (o : Object α) (ts : List Target) (method : CastMethod) (choices : AnnouncementChoices) (stage : CastStage) (modes : ModeChoices) :
    Decidable (Castable v book o ts method choices stage modes) := by cases stage <;> unfold Castable <;> infer_instance

end Qedh
