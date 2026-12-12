import Qedh.Rules.CR601Divisions
import Qedh.Rules.CR118Costs
import Qedh.Rules.CR106Mana
import Qedh.Rules.CR605ManaAbilities
import Qedh.Rules.CR400Zones
import Qedh.Rules.CR702ManaSubstitutions
import Qedh.Rules.CR700Expend
import Qedh.Rules.CR702TurnCasting
import Qedh.Rules.CR611Durations

namespace Qedh

variable {α : Type} [DecidableEq α]

/-- CR 716.3d, 723.3c. These permissions supply an origin and leave
ordinary timing and the spell's other casting requirements in force. -/
def Situation.insetCastOrigin (v : Situation α) (original spell : Object α) : Bool :=
  (spell.card.castInset.isNone && original.canPlayAfterAdventure v.actor) ||
    original.canCastPreparedCopy v.board v.actor

/-- CR 604.6. An independent grant with the ordinary price can open a zone for
a card's own casting method. A grant tied to a special window keeps that limit. -/
def Situation.hasCastOrigin [DecidableEq α] (v : Situation α) (book : Rulebook α)
    (spell : Object α) (proposed : ProposedSpell α) : Bool :=
  spell.mayPlayByMayhem v.actor v.game.turn || v.insetCastOrigin spell proposed.spell ||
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
  (spell.zone == .hand v.actor && flashTiming ()) ||
    (spell.mayPlayByMayhem v.actor v.game.turn && CastTiming.normal.allowsWith v proposed.spell flashTiming) ||
    (v.insetCastOrigin spell proposed.spell && CastTiming.normal.allowsWith v proposed.spell flashTiming) ||
    v.hasPlayRule book fun src text scope link =>
    text.grantsCast v src spell proposed link scope flashTiming (fun () => v.hasCastOrigin book spell proposed)

abbrev OrdinaryCast (v : Situation α) (o : Object α) : Prop :=
  o.zone = .hand v.actor ∧ NormalCastTiming v o

def spellType (f : Face α) : Bool :=
  !f.types.contains .land && (f.isPermanentSpell || f.types.contains .instant || f.types.contains .sorcery)

def spellTargetCounts? (v : Situation α) (book : Rulebook α) (spell : Object α)
    (chosen : List Target) : Option (List Nat) := do
  let text ← spell.selectedSpell? book
  let ctx := {v.game.targetContext with board := v.board, proposedController := some v.actor, proposedSource := some spell}
  let counts ← (TargetSchema.ofBodies text.bodies).checkedCounts? ctx (.spell spell.ref) chosen spell.card.targetCounts
  guard (divisionsFit v.game (.spell spell) text.bodies counts spell.card.divisions)
  return counts

def targetsFit (v : Situation α) (book : Rulebook α) (spell : Object α)
    (chosen : List Target) : Bool :=
  (spellTargetCounts? v book spell chosen).isSome

/-- CR 601.2f–g. The same locked price and state checks start both the
legality search and the committed payment. -/
def Situation.lockSpell (v : Situation α) (book : Rulebook α) (spell : Object α)
    (declared : CostDeclaration) (counts : List Nat) (origin : Option (State α × Ref)) : State α :=
  let moved := match origin with
    | some (before,r) => recordCardDepartures book before v.game [r]
    | none => v.game
  let locked := moved.edit spell.ref fun c =>
    {c with declaredCost := some declared, targetCounts := counts, proposedAdditions := []}
  let shown := if spell.card.splices.isEmpty then locked else
    revealCards book locked v.actor (spell.card.splices.map (·.choice.card))
  let watched := shown.watchDurations (fun _ => v.board) (.spell spell.ref) spell.ref v.actor
    (((spell.selectedSpell? book).map SelectedSpell.bodies).getD [])
  ({watched with window := .manaPayment v.actor} : State α).observeStateTriggers book

private def SpellPaymentPart.payNonmana? (part : SpellPaymentPart) (book : Rulebook α) (s : State α)
    (payer : Player) (spell : Ref) (cost : CostDeclaration) (zones : List BoundZoneCost)
    (taps : List BoundTapGroup) (reveals : List BoundRevealCost) : Option (State α) :=
  match part with
  | .mana => none
  | .life => payLife? book s payer cost.total.life
  | .zone i => do
    let bound ← zones.find? (·.component == i)
    payZoneCosts? book s payer (.spell spell) [bound]
  | .tap i => do
    let bound ← taps[i]?
    bound.paySpellTap? book s payer spell
  | .reveal i => do
    let bound ← reveals[i]?
    bound.pay? book s payer (.spell spell)

private def CostDeclaration.paymentParts (d : CostDeclaration) (zones : List BoundZoneCost)
    (taps : List BoundTapGroup) (reveals : List BoundRevealCost) : List SpellPaymentPart :=
  .mana :: ((if d.total.life > 0 then [.life] else []) ++ reveals.map (fun group => .reveal group.component) ++
    zones.map (fun z => .zone z.component) ++ taps.map (fun group => .tap group.component))

private def SpellPaymentPart.isZone : SpellPaymentPart → Bool
  | .zone _ => true
  | _ => false

private def CostDeclaration.paySpellMana? (d : CostDeclaration) (book : Rulebook α) (s : State α)
    (payer : Player) (spell : Ref) (substitutions : List ManaSubstitution) (spent : List Mana) : Option (State α) := do
  let paid ← payManaWithSubstitutions? book s payer spell d substitutions spent
  return paid.recordCastingMana book payer spell spent

/-- CR 601.2h. Each locked component is paid once. Zone components
retain the relative order chosen in the zone payment declaration. -/
def CostDeclaration.orderedSpellPayment? (d : CostDeclaration) (book : Rulebook α) (s : State α)
    (payer : Player) (spell : Ref) (payment : Payment) : Option (State α) := do
  let zones ← ZoneCost.bindPayments? d.zoneCosts spell d.choices.zonePayments
  let taps ← SpellTapCost.bindPayments? d.tapCosts d.choices.spellTapPayments
  let reveals ← RevealCost.bindPayments? d.revealCosts spell d.choices.revealPayments
  let required := d.paymentParts zones taps reveals
  let parts := if payment.spellOrder.isEmpty then required else payment.spellOrder
  guard (decide (parts.Perm required) &&
    parts.filter SpellPaymentPart.isZone == required.filter SpellPaymentPart.isZone)
  parts.foldlM (init := s) fun st part =>
    match part with
    | .mana => d.paySpellMana? book st payer spell payment.substitutions payment.spent
    | other => other.payNonmana? book st payer spell d zones taps reveals

private def CostDeclaration.planSpellPayment? (d : CostDeclaration) (book : Rulebook α)
    (funded : State α) (payer : Player) (spell : Ref) (zones : List BoundZoneCost)
    (taps : List BoundTapGroup) (reveals : List BoundRevealCost) : Option Payment := do
  let parts := d.paymentParts zones taps reveals
  let payment ← search parts.length parts funded
  return if payment.spellOrder == parts then {payment with spellOrder := []} else payment
where
  search (fuel : Nat) (remaining : List SpellPaymentPart) (s : State α) : Option Payment := do
    if remaining.isEmpty then return {}
    let fuel + 1 := fuel | none
    let nextZone := remaining.find? SpellPaymentPart.isZone
    remaining.findSome? fun part => do
      guard (!part.isZone || nextZone == some part)
      let tail := remaining.erase part
      match part with
      | .mana =>
        findManaSubstitutions? s payer spell d.total.mana fun substitutions residual => do
          let spent ← chooseFromPool? book s payer (d.spending.units residual)
          let paid ← d.paySpellMana? book s payer spell substitutions spent
          let rest ← search fuel tail paid
          return {rest with spent, substitutions, spellOrder := .mana :: rest.spellOrder}
      | other =>
        let paid ← other.payNonmana? book s payer spell d zones taps reveals
        let rest ← search fuel tail paid
        return {rest with spellOrder := other :: rest.spellOrder}

/-- A continuous grant, including one whose selector becomes true during
payment, can supply the keyword on the actual stack spell. -/
def Situation.needsSpellPaymentSearch (v : Situation α) (spell : Object α) (d : CostDeclaration) : Bool :=
  let keyword := Keyword.substitutesMana
  let supplies := fun (a : Ability α) => a.keyword?.any keyword
  let grants := fun change => match change with
    | TemporaryChange.keyword k => keyword k
    | _ => false
  !d.zoneCosts.isEmpty || !d.tapCosts.isEmpty || !d.revealCosts.isEmpty || (d.total.mana != {} &&
    (spell.values.face.keywords.any keyword || spell.card.characteristicFace.keywords.any keyword ||
      !spell.card.stickers.isEmpty ||
      v.game.effects.any (fun e => e.supplies supplies ||
        e.anyChange (fun | .grantKeyword k => keyword k | _ => false)) ||
      v.board.any (fun o => o.values.face.abilities.any fun
        | .continuous rule _ => grants rule.change || rule.additional.any grants
        | _ => false)))

def Situation.findZoneSpellPayment? (v : Situation α) (book : Rulebook α) (spell : Object α)
    (ts : List Target) (d : CostDeclaration) (origin : Option (State α × Ref)) : Option Payment := do
  let counts ← spellTargetCounts? v book spell ts
  let zones ← ZoneCost.bindPayments? d.zoneCosts spell.ref d.choices.zonePayments
  let taps ← SpellTapCost.bindPayments? d.tapCosts d.choices.spellTapPayments
  let reveals ← RevealCost.bindPayments? d.revealCosts spell.ref d.choices.revealPayments
  let paying := v.lockSpell book spell d counts origin
  findFundingWith? book paying v.actor d.total.mana fun funded =>
    d.planSpellPayment? book funded v.actor spell.ref zones taps reveals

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
        if !v.needsSpellPaymentSearch o d then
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

def Situation.castMethods [DecidableEq α] (v : Situation α) (book : Rulebook α)
    (forCard : Option (Object α) := none) : List CastMethod :=
  let originals : Board α := forCard.elim v.board (fun o => [o])
  let alternatives := originals.flatMap fun original =>
    let prospective := (original.castFaceCandidates v.actor).filterMap fun face =>
      (v.announceCast? book original [] (face := face)).bind (·.proposedSpell? original.ref)
    let stack := prospective.flatMap (·.spell.stackAlternatives false)
    (stack ++ original.stackAlternatives true).flatMap fun (location, permission) =>
      [ManaSpending.asProduced, .anyColor, .anyType].map fun spending =>
        CastMethod.usingAlternative location permission spending
  [.ordinary,.plotted] ++ ((originals.flatMap (·.graveyardCastMethods v.actor)) ++ alternatives).eraseDups ++ v.board.flatMap fun source =>
    source.values.face.abilities.zipIdx.flatMap fun (ability, i) => match source.playRules? book ability with
    | some (text,scope) => text.castPermissions.zipIdx.filterMap fun (g,j) =>
      if scope.admits g.condition.requiresThisCard then some (.granted source.ref i j g.price g.spending) else none
    | _ => []

/-- CR 608.2g and 118.9. An instruction can supply the origin and timing
for a cast. The selected alternative must still apply to the proposed spell. -/
def StackCastAlternative.allowsInstructedCast (permission : StackCastAlternative) (v : Situation α)
    (where_ : CastAbilityLocation) (original : Object α) (proposed : ProposedSpell α) : Bool :=
  permission.kind != .sneak && permission.matchesAbility where_ original proposed.spell &&
    permission.turnRequirementsMet v.game v.actor proposed.spell

/-- A stack alternative supplies a price and can change timing. A cast
from another zone also needs an independent permission opening that zone. -/
def StackCastAlternative.allows (permission : StackCastAlternative) (v : Situation α) (book : Rulebook α)
    (original : Object α) (proposed : ProposedSpell α) (spending : ManaSpending) : Bool :=
  let sneak := permission.kind == .sneak
  let flashTiming := fun () => v.asThoughFlash book original proposed
  let ordinaryTiming := CastTiming.normal.allowsWith v proposed.spell flashTiming
  let permitTiming := fun (timing : CastTiming) =>
    (sneak && timing == .normal) || timing.allowsWith v (original.forCastTiming proposed.spell) flashTiming
  let ownOrigin := original.zone == .hand v.actor || original.mayPlayByMayhem v.actor v.game.turn ||
    v.insetCastOrigin original proposed.spell
  let fromOwnOrigin := ownOrigin && spending == .asProduced && (sneak || ordinaryTiming)
  let fromGrant := fun () => v.hasPlayRule book fun source rules scope link =>
    rules.castPermissions.any fun grant =>
      grant.price == .printed && (spending == .asProduced || spending == grant.spending) &&
      grant.availableFrom scope v.actor original (fun () => v.hasCastOrigin book original proposed) &&
      grant.condition.test v source original proposed link && permitTiming grant.timing
  permission.turnRequirementsMet v.game v.actor proposed.spell &&
  (!sneak || (decide (HasPriority v) && v.game.active == v.actor && v.game.step == .blockers &&
    v.game.afterBlockers)) && (fromOwnOrigin || fromGrant ())

/-- CR 702.170d. The designation and turn survive losing the plot ability in exile. -/
def CastMethod.Permitted (method : CastMethod) (v : Situation α) (book : Rulebook α) (o : Object α) (proposed : ProposedSpell α := ⟨v.board, o⟩) : Prop :=
  match method with
  | .ordinary => OrdinaryCast v (o.forCastTiming proposed.spell) ∨ extraCastPermission v book o proposed = true
  | .granted source ability index price spending =>
    (v.grant? book source ability index o proposed).any (fun (giver,grant,link) =>
      grant.price == price && grant.spending == spending && grant.condition.eval v giver o (proposed := proposed) (link := link) &&
      grant.timing.allowsWith v (o.forCastTiming proposed.spell) (fun () => v.asThoughFlash book o proposed)) = true
  | .plotted => o.zone = .exile ∧ o.card.owner = v.actor ∧ MainTiming v ∧
      o.card.plottedOn.any (· < v.game.turn) = true
  | .fromGraveyard i permission =>
    (permission.permits v.actor v.game.turn i o proposed.spell &&
      CastTiming.normal.allowsWith v proposed.spell (fun () => v.asThoughFlash book o proposed)) = true
  | .usingAlternative location permission spending =>
    (permission.matchesAbility location o proposed.spell && permission.allows v book o proposed spending) = true

instance (method : CastMethod) (v : Situation α) (book : Rulebook α) (o : Object α) (proposed : ProposedSpell α) :
    Decidable (method.Permitted v book o proposed) := by cases method <;> unfold CastMethod.Permitted <;> infer_instance

def Castable (v : Situation α) (book : Rulebook α) (o : Object α) (ts : List Target)
    (method : CastMethod := .ordinary) (choices : AnnouncementChoices := {}) (stage := CastStage.funded)
    (modes : ModeChoices := []) (face : CastFace := .front) : Prop :=
  Present (v.announceCast? book o ts (.byAction method) choices modes face) fun announced =>
    Present (announced.proposedSpell? o.ref) fun proposed =>
      method.Permitted v book o proposed ∧
        AnnouncedChoices announced book proposed.spell ts method.price choices stage method.spending (some (v.game,o.ref))

instance (v : Situation α) (book : Rulebook α) (o : Object α) (ts : List Target) (method : CastMethod)
    (choices : AnnouncementChoices) (stage : CastStage) (modes : ModeChoices) (face : CastFace) :
    Decidable (Castable v book o ts method choices stage modes face) := by cases stage <;> unfold Castable <;> infer_instance

end Qedh
