import Qedh.Rules.CR611Durations
import Qedh.Rules.CR301Artifacts
import Qedh.Rules.CR601Proposal
import Qedh.Rules.CR119Life
import Qedh.Rules.CR118ZonePayments
import Qedh.Rules.CR106Payment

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
  untapSource : Bool
  zoneCosts : List BoundZoneCost
  deriving DecidableEq, Repr

def Object.canCrew [DecidableEq α] (creature : Object α) (book : Rulebook α) (board : Board α) : Bool :=
  !board.any fun source => source.values.face.abilities.any fun ability => match source.activeText? book ability with
    | some (.staticRules rules) => rules.prohibitions.any fun
      | .crew self which who => (!self || source.ref == creature.ref) && which.matches board creature &&
          creature.values.controller.any (who.includes source.controllerOrOwner)
      | _ => false
    | _ => false

private def payTapGroup? (s : State α) (book : Rulebook α) (actor : Player) (source : Ref)
    (group : Option TapGroupCost) (chosen : List Ref) (isCrew : Bool) : Option (State α) := do
  let some cost := group | do guard chosen.isEmpty; return s
  guard (decide chosen.Nodup && cost.count.admits chosen.length)
  let board := s.board
  let members ← chosen.mapM board.lookup
  guard (members.all fun o => o.zone == .battlefield && o.values.controller == some actor && !o.card.tapped &&
    (!cost.otherThanSource || o.ref != source) && cost.objects.matches board o && (!isCrew || o.canCrew book board))
  guard (cost.minimumPower.all fun n => (members.map (fun o => (o.stat? .power .current).getD 0)).sum ≥ (n : Int))
  let tapped := chosen.foldl (fun st r => st.edit r fun c => {c with tapped := true}) s
  if !isCrew then return tapped
  return recordEventBatchOn book tapped.board tapped (chosen.map fun r => .crews r source)

/-- CR 602.2. Select an occurrence on the derived source face and capture its
text, source generation and controller before any payment or response. -/
def activation? (v : Situation α) (book : Rulebook α) (r : Ref) (index : Nat)
    (ts : List Target) (choices : AnnouncementChoices := {}) (mode : Nat := 0) (modes : Option (List Nat) := none) : Option (ActivationPayment × State α) := do
  let o ← v.board.lookup r
  guard (o.controllerOrOwner == v.actor)
  let entry ← o.values.face.abilities[index]?
  let chosen ← (o.activationModes book entry)[mode]?
  guard (chosen.timing.allows v && chosen.sourceCondition.matches v.board o)
  let cost := chosen.cost
  let program ← chosen.program.announce? modes
  let bodies ← program.bodies?
  guard (!(cost.tapSource || cost.untapSource || cost.loyalty.isSome) || o.zone == .battlefield)
  let zoneCosts ← ZoneCost.bindPayments? cost.zoneCosts r choices.zonePayments
  guard (!cost.tapSource || canTapSource v.actor o)
  guard (!cost.untapSource || (!cost.tapSource && canUseTapSymbol v.actor o))
  let base ← cost.announcedBase? choices.toCostChoices
  if cost.loyalty.isSome then
    guard (decide (MainTiming v) && o.card.lastLoyaltyTurn != some v.game.turn)
  let original : AbilityInstance α :=
    ⟨v.game.nextAbilityId, r, index, entry.key?, v.actor, .activation cost mode, program, [], none, [], none, choices.targetCounts, choices.divisions⟩
  let provisional := v.game.pushAbility original ts
  let atStack : Situation α := ⟨provisional,provisional.board,v.actor⟩
  let src ← atStack.board.lookup r
  let declared ← declareCost? (atStack.costAdjustments book chosen.subject src ts)
    (some base) false choices.toCostChoices
  let schema := TargetSchema.ofBodies bodies
  let targetCounts ← schema.checkedCounts? provisional.targetContext (.ability original.id) ts choices.targetCounts
  let ability := {original with declaredCost := some declared, targetCounts}
  let announced := (v.game.pushAbility ability ts).watchAbility v.board ability
  let subject := StackObject.ability ⟨ability, ts, 0⟩
  guard (divisionsFit announced subject bodies targetCounts choices.divisions)
  let payment : ActivationPayment := {
    mana := declared.manaToSpend
    life := declared.total.life
    untapSource := cost.untapSource
    zoneCosts }
  -- Mana abilities precede payment. An untapped source may become tapped
  -- by such an ability, and an initially tapped source cannot fund its own untap.
  if cost.untapSource && !o.card.tapped then
    let paymentState := {announced with window := .manaPayment v.actor}
    let paying : Situation α := ⟨paymentState, paymentState.board, v.actor⟩
    let src ← paying.board.lookup r
    guard ((payment.mana.generic > 0 || !payment.mana.exact.isEmpty) && !(permittedOutputs paying book src).isEmpty)
  let announced := {announced with nextAbilityId := v.game.nextAbilityId + 1}
  let reserved := if cost.tapSource then announced.edit r (fun c => {c with tapped := true}) else announced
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
    let delta := -(cost.spendCounters.count k : Int)
    let req : CounterRequest := ⟨.player v.actor,k,delta,some v.actor,false⟩
    guard (req.actual book st.board ((st.playerCounters v.actor).count k) == delta)
    return changeCounterBatch book st.board st [req]
  if zoneCosts.isEmpty then guard (payLife? book reserved v.actor payment.life).isSome
  return (payment, { reserved with window := .manaPayment v.actor })

/-- CR 601.2h, 602.2b. Recheck each nonmana payment after any mana abilities.
A failure rejects the whole proposed move. -/
def ActivationPayment.finish? (price : ActivationPayment) (book : Rulebook α) (funded : State α)
    (p : Player) (source : Ref) (id : Nat) : Option (State α) := do
  let paid ← payLife? book funded p price.life
  let paid ← if price.untapSource then do
    let src ← paid.board.lookup source
    guard src.card.tapped
    pure (untapObjects book paid [source])
    else pure paid
  payActivationZoneCosts? book paid p id price.zoneCosts

/-- Tapping a mana source can change which objects meet a cost's description.
Try available mana actions in their actual positions. Each one taps a distinct
permanent, so the number of cards bounds the recursion. -/
def ActivationPayment.findPayment? (price : ActivationPayment) (book : Rulebook α) (s : State α)
    (p : Player) (source : Ref) (id : Nat) : Option Payment :=
  search s.cards.length s
where
  search (fuel : Nat) (st : State α) : Option Payment := Id.run do
    let required := st.board.spendableMana book p price.mana
    let pool := (st.mana p).map fun m => (none, [m])
    if let some payment := Payment.choose? (required.exact.map some ++ List.replicate required.generic none) pool then
      if let some (_,funded) := payFromPool? book st p price.mana payment.spent then
        if (price.finish? book funded p source id).isSome then return some payment
    if price.mana == {} then return none
    match fuel with
    | 0 => return none
    | n + 1 =>
      let b := st.board
      return b.findSome? fun o => (permittedOutputs ⟨st,b,p⟩ book o).findSome? fun m => do
        let rest ← search n (produceMana st p o.ref m book)
        return {rest with taps := (o.ref,m) :: rest.taps}

abbrev Activatable (v : Situation α) (book : Rulebook α) (r : Ref) (i : Nat) (ts : List Target) (choices : AnnouncementChoices := {}) (mode : Nat := 0) (modes : Option (List Nat) := none) : Prop :=
  HasPriority v ∧ Present (activation? v book r i ts choices mode modes) fun (cost, paying) =>
    if cost.zoneCosts.isEmpty then
      CanFund (paying.board.spendableMana book v.actor cost.mana) (paying.mana v.actor) (fundingSources ⟨paying, paying.board, v.actor⟩ book)
    else (cost.findPayment? book paying v.actor r v.game.nextAbilityId).isSome = true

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
  cases a <;> simp_all [Ability.text?, Ability.category]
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
