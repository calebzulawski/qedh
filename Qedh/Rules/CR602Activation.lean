import Qedh.Rules.CR611Durations
import Qedh.Rules.CR301Artifacts
import Qedh.Rules.CR601Proposal
import Qedh.Rules.CR119Life
import Qedh.Rules.CR118ZonePayments
import Qedh.Rules.CR118CounterPayments
import Qedh.Rules.CR106Payment
import Qedh.Rules.CR701Reveal
import Qedh.Rules.CR115TargetEvents

namespace Qedh

variable {α : Type} [DecidableEq α]

/-- CR 118.13a and 602.2b. Resolve the printed price before applying changes.
The declared X is shared by every variable component of the activation. -/
def ActivationCost.announcedBase? (cost : ActivationCost) (choices : CostChoices) : Option ResourceCost :=
  (ResourcePrice.mk cost.mana cost.life).payment? choices.x choices.symbolPayments (cost.loyalty == some .minusX)

theorem ActivationCost.announcedBase_iff (cost : ActivationCost) (choices : CostChoices) :
    (cost.announcedBase? choices).isSome = true ↔
      (choices.x = 0 ∨ .variable ∈ cost.mana.symbols ∨ cost.loyalty = some .minusX) ∧
      choices.symbolPayments ∈ symbolAnnouncements choices.x cost.mana.symbols := by
  simpa only [ActivationCost.announcedBase?, beq_iff_eq] using
    (ResourcePrice.mk cost.mana cost.life).payment_iff choices.x choices.symbolPayments (cost.loyalty == some .minusX)

/-- The stack retains the printed activation. The payment window receives the
fixed price and the source actions still due after mana production. -/
structure ActivationPayment extends ResourceCost where
  id : Nat
  untapSource : Bool
  zoneCosts : List BoundZoneCost
  sourceCounters : List (CounterKind × Nat)
  revealCosts : List BoundRevealCost
  order : List ActivationPaymentPart
  deriving DecidableEq, Repr

def ActivationPayment.needsPaymentSearch (price : ActivationPayment) : Bool :=
  !price.zoneCosts.isEmpty || !price.sourceCounters.isEmpty || !price.revealCosts.isEmpty

private def ActivationPaymentPart.isZone : ActivationPaymentPart → Bool
  | .zone _ => true
  | _ => false

private def ActivationPayment.parts? (price : ActivationPayment) : Option (List ActivationPaymentPart) := do
  let required := (if price.life > 0 then [.life] else []) ++
    (if price.untapSource then [.untap] else []) ++
    (List.range price.sourceCounters.length).map .counter ++
    price.revealCosts.map (fun cost => .reveal cost.component) ++
    price.zoneCosts.map (fun cost => .zone cost.component)
  if price.order.isEmpty then return required
  guard (decide (price.order.Perm required) &&
    price.order.filter ActivationPaymentPart.isZone == required.filter ActivationPaymentPart.isZone)
  return price.order

def Object.canCrew [DecidableEq α] (creature : Object α) (book : Rulebook α) (board : Board α) : Bool :=
  !board.any fun source => source.values.face.abilities.any fun ability => match source.activeText? book ability with
    | some (.staticRules rules) => rules.prohibitions.any fun
      | .crew self which who => (!self || source.ref == creature.ref) && which.matches board creature &&
          creature.values.controller.any (who.includes source.controllerOrOwner)
      | _ => false
    | _ => false

/-- CR 602.5, 702.29f. One prohibition covers ordinary cycling and every
typecycling ability, independently of which card supplies the activation. -/
def Situation.canCycle (v : Situation α) (book : Rulebook α) : Bool :=
  !v.hasAbilityRule book fun source rules => rules.prohibitions.any fun
    | .cycleCards players => players.includes source.controllerOrOwner v.actor
    | _ => false

private def payTapGroup? (s : State α) (book : Rulebook α) (actor : Player) (source : Ref)
    (group : Option TapGroupCost) (chosen : List Ref) (isCrew : Bool) : Option (State α) := do
  let some cost := group | do guard chosen.isEmpty; return s
  let board := s.board
  let members ← cost.members? board actor source chosen
  guard (!isCrew || members.all (·.canCrew book board))
  let tapped := chosen.foldl (fun st r => st.edit r fun c => {c with tapped := true}) s
  if isCrew then
    let current := s.observeControlAfterStatusChange tapped.expireDurations
    return recordEventBatchOn book current.board current (chosen.map fun r => .crews r source)
  return recordTaps book s tapped chosen

/-- CR 602.2. Select an occurrence on the derived source face and capture its
text, source generation and controller before any payment or response. -/
def activation? (v : Situation α) (book : Rulebook α) (r : Ref) (index : Nat)
    (ts : List Target) (choices : AnnouncementChoices := {}) (mode : Nat := 0) (modes : Option (List Nat) := none) : Option (ActivationPayment × State α) := do
  let o ← v.board.lookup r
  guard (o.controllerOrOwner == v.actor && choices.spellAdditions.isEmpty && choices.splices.isEmpty &&
    choices.spellTapPayments.isEmpty)
  guard (!v.forbidsActivation book o false)
  let entry ← o.values.face.abilities[index]?
  let chosen ← (o.activationModes book entry)[mode]?
  guard (chosen.timing.allows v && chosen.sourceCondition.matches v.board o)
  guard (chosen.subject != .cyclingAbility || v.canCycle book)
  let cost := chosen.cost
  let program ← chosen.program.announce? modes
  let bodies ← program.bodies?
  guard (!(cost.tapSource || cost.untapSource || cost.loyalty.isSome) || o.zone == .battlefield)
  guard (!cost.tapSource || canTapSource v.actor o)
  guard (!cost.untapSource || (!cost.tapSource && canUseTapSymbol v.actor o))
  let base ← cost.announcedBase? choices.toCostChoices
  if cost.loyalty.isSome then
    guard (decide (MainTiming v) && o.card.lastLoyaltyTurn != some v.game.turn)
  let revealed := if !o.zone.isPublic && o.card.kind == .card then [r] else []
  let started := if revealed.isEmpty then v.game else revealCards book v.game v.actor revealed
  let original : AbilityInstance α :=
    {id := started.nextAbilityId, source := r, index, key := entry.key?, controller := v.actor,
      origin := .activation cost mode, program, targetCounts := choices.targetCounts,
      divisions := choices.divisions, link := entry.link?, sourceFaceChanges := o.card.faceChanges}
  let provisional := started.pushAbility original ts revealed
  let atStack : Situation α := ⟨provisional,provisional.board,v.actor⟩
  let src ← atStack.board.lookup r
  let declared ← declareCost? (atStack.costAdjustments book chosen.subject src ts)
    (some base) false choices.toCostChoices
  let zoneCosts ← ZoneCost.bindPayments? (declared.zoneCosts cost.zoneCosts) r choices.zonePayments
  let revealCosts ← RevealCost.bindPayments? (declared.revealCosts cost.revealCosts) r choices.revealPayments
  let schema := TargetSchema.ofBodies bodies
  let targetCounts ← schema.checkedCounts? provisional.targetContext (.ability original.id) ts choices.targetCounts
  let ability := {original with declaredCost := some declared, targetCounts}
  let announced := (started.pushAbility ability ts revealed).watchAbility v.board ability
  let subject := StackObject.ability ⟨ability, ts, 0, revealed⟩
  guard (divisionsFit announced subject bodies targetCounts choices.divisions)
  let payment : ActivationPayment := {
    id := original.id
    mana := declared.manaToSpend
    life := declared.total.life
    untapSource := cost.untapSource
    zoneCosts
    sourceCounters := cost.removeCountersFromSource
    revealCosts
    order := choices.activationCostOrder }
  guard payment.parts?.isSome
  -- Mana abilities precede payment. An untapped source may become tapped
  -- by such an ability, and an initially tapped source cannot fund its own untap.
  if cost.untapSource && !o.card.tapped then
    let paymentState := {announced with window := .manaPayment v.actor}
    let paying : Situation α := ⟨paymentState, paymentState.board, v.actor⟩
    let src ← paying.board.lookup r
    guard ((payment.mana.generic > 0 || !payment.mana.exact.isEmpty) && !(permittedOutputs paying book src).isEmpty)
  let announced := {announced with nextAbilityId := original.id + 1}
  let announced := recordTargetAcquisitions book announced subject.spellOrAbilityInfo
  let reserved := if cost.tapSource then announced.tapObjects [r] book else announced
  let reserved ← payTapGroup? reserved book v.actor r cost.tapGroup choices.tappedForCost (chosen.subject == .crewAbility)
  let reserved ← match cost.loyalty with
    | none => pure reserved
    | some symbol => do
      let delta := declared.loyaltyCost symbol
      guard ((o.card.counters.count .loyalty : Int) + delta ≥ 0)
      let req : CounterRequest := ⟨.object r,.loyalty,delta,some v.actor,false⟩
      let actual := req.actual book reserved.board (o.card.counters.count .loyalty)
      guard (delta == 0 || (delta > 0 && actual > 0) || (delta < 0 && actual == delta))
      let changed := changeCounterBatch book reserved.board reserved [req]
      pure (changed.edit r fun c => {c with lastLoyaltyTurn := some v.game.turn})
  let reserved ← cost.spendCounters.eraseDups.foldlM (init := reserved) fun st k => do
    removeExactCounters? book st v.actor (.player v.actor) k (cost.spendCounters.count k)
  if zoneCosts.isEmpty then guard (payLife? book reserved v.actor payment.life).isSome
  return (payment, { reserved with window := .manaPayment v.actor })

/-- CR 601.2h, 602.2b. Recheck each nonmana payment after any mana abilities.
A failure rejects the whole proposed move. -/
def ActivationPayment.finish? (price : ActivationPayment) (book : Rulebook α) (funded : State α)
    (p : Player) (source : Ref) : Option (State α) := do
  let parts ← price.parts?
  parts.foldlM (init := funded) fun st part =>
    match part with
    | .life => payLife? book st p price.life
    | .untap => do
      let src ← st.board.lookup source
      guard src.card.tapped
      return untapObjects book st [source]
    | .counter i => do
      let (kind, amount) ← price.sourceCounters[i]?
      removeExactCounters? book st p (.object source) kind amount
    | .zone i => do
      let bound ← price.zoneCosts.find? (·.component == i)
      payActivationZoneCosts? book st p price.id [bound]
    | .reveal i => do
      let bound ← price.revealCosts[i]?
      bound.pay? book st p (.ability price.id)

def ActivationPayment.findPayment? (price : ActivationPayment) (book : Rulebook α) (s : State α)
    (p : Player) (source : Ref) : Option Payment :=
  findManaPayment? book s p price.mana fun funded => price.finish? book funded p source

abbrev Activatable (v : Situation α) (book : Rulebook α) (r : Ref) (i : Nat) (ts : List Target) (choices : AnnouncementChoices := {}) (mode : Nat := 0) (modes : Option (List Nat) := none) : Prop :=
  HasPriority v ∧ Present (activation? v book r i ts choices mode modes) fun (cost, paying) =>
    if cost.needsPaymentSearch then (cost.findPayment? book paying v.actor r).isSome = true
    else (Situation.mk paying paying.board v.actor).CanPayMana book cost.mana

private theorem atLocation_category (text active : AbilityText) (location : AbilityLocation) (ordinary : Bool)
    (found : text.atLocation location ordinary = some active) : active.category = text.category := by
  induction text generalizing ordinary with
  | «scoped» scope inner ih =>
    simp only [AbilityText.atLocation] at found
    split at found
    · exact ih _ found
    · contradiction
  | _ => cases ordinary <;> simp [AbilityText.atLocation] at found <;> subst active <;> rfl

private theorem text_category (book : Rulebook α) (a : Ability α) (text : AbilityText)
    (found : a.text? book = some text) : a.category book = text.category := by
  cases a <;> simp_all [Ability.text?, Ability.category, AbilityText.cycling]
  case cycling =>
    subst text
    rfl
  case keyword kw =>
    cases kw <;> simp_all [AbilityText.returnUnlessMarked] <;> subst text <;> rfl

private theorem active_category (o : Object α) (book : Rulebook α) (a : Ability α) (text : AbilityText)
    (found : o.activeText? book a = some text) : a.category book = text.category := by
  obtain ⟨raw, inBook, located⟩ := Option.bind_eq_some_iff.mp found
  exact (text_category book a raw inBook).trans (atLocation_category raw text _ _ located).symm

/-- CR 602.1c. Every mode exposed for an ordinary activation comes from an
activated ability, including keyword expansions and zone-scoped definitions. -/
theorem Object.activationMode_category (o : Object α) (book : Rulebook α) (a : Ability α)
    (mode : ActivationMode) (chosen : mode ∈ o.activationModes book a) : a.category book = .activated := by
  unfold Object.activationModes at chosen
  split at chosen
  · rfl
  · rfl
  · split at chosen
    · rename_i found
      exact active_category o book a _ found
    · rename_i found
      exact active_category o book a _ found
    · contradiction

/-- CR 602.1c for the separate tap-for-mana action. Each offered output
comes from an activated ability on the derived face. -/
theorem Face.tapMana_has_activated_source (face : Face α) (book : Rulebook α) (unit : Mana)
    (available : unit ∈ face.tapMana) : ∃ a ∈ face.abilities, a.category book = .activated := by
  obtain ⟨a, member, output⟩ := List.mem_flatMap.mp available
  refine ⟨a, member, ?_⟩
  split at output <;> simp_all [Ability.category]

end Qedh
