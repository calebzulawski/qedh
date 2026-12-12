import Qedh.Proposal
import Qedh.Rules.CR107Numbers
import Qedh.Rules.CR121Draw
import Qedh.Rules.CR701Actions
import Qedh.Rules.CR118ZonePayments
import Qedh.Rules.CR118RevealPayments
import Qedh.Rules.CR118CounterPayments
import Qedh.Rules.CR702SpellAdditions
import Qedh.Rules.CR702GraveyardCasting
import Qedh.Rules.CR702ReturnCasting

namespace Qedh

/-- CR 118.7a–d. A specific reduction removes one matching unit if possible.
The excess reduces generic mana. Natural subtraction stops at zero. -/
def Cost.reduce (c : Cost) : ManaComponent → Cost
  | .generic n => {c with generic := c.generic - n}
  | .unit m => if c.exact.contains m then {c with exact := c.exact.erase m}
    else {c with generic := c.generic - 1}

theorem Cost.reduce_generic (c : Cost) (n : Nat) :
    c.reduce (.generic n) = ⟨c.exact,c.generic - n⟩ := rfl

theorem Cost.reduce_unit (c : Cost) (m : Mana) :
    c.reduce (.unit m) = if m ∈ c.exact then {c with exact := c.exact.erase m}
      else {c with generic := c.generic - 1} := by simp [Cost.reduce]

/-- CR 118.7b–d. For any number of identical colored or colorless
reductions, only the excess over the matching requirement reduces generic mana. -/
theorem Cost.reduce_units (c : Cost) (m : Mana) (n : Nat) :
    let result := (List.replicate n (.unit m)).foldl Cost.reduce c
    result.exact.count m = c.exact.count m - n ∧ result.generic = c.generic - (n - c.exact.count m) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.foldl_cons]
    obtain ⟨units,generic⟩ := ih (c.reduce (.unit m))
    by_cases present : m ∈ c.exact
    · have positive := List.count_pos_iff.mpr present
      simp only [Cost.reduce_unit, if_pos present, List.count_erase_self] at units generic ⊢
      omega
    · have zero := List.count_eq_zero_of_not_mem present
      simp only [Cost.reduce_unit, if_neg present, zero] at units generic ⊢
      omega

/-- CR 118.7e–g. Only hybrid reductions consume a choice. A Phyrexian
reduction never pays life. A snow reduction removes generic mana. -/
def ManaSymbol.reductionParts : ManaSymbol → List ManaComponent
  | .single x => [x]
  | .hybrid a b => [a,b]
  | .phyrexian color => [.unit (.colored color)]
  | .hybridPhyrexian a b => [.unit (.colored a),.unit (.colored b)]
  | .snow => [.generic 1]
  | .variable => [.generic 0]

def Cost.reduceSymbols? (cost : Cost) (symbols : List ManaSymbol) (halves : List ManaComponent) : Option Cost := do
  let (reduced, unused) ← symbols.foldlM (init := (cost,halves)) fun (c, remaining) symbol => do
    match symbol.reductionParts with
    | [part] => return (c.reduce part,remaining)
    | parts =>
      let chosen :: rest := remaining | none
      guard (parts.contains chosen)
      return (c.reduce chosen,rest)
  guard unused.isEmpty
  return reduced

/-- CR 601.2f. Increases and selected additional costs are included before
reductions. Effects that directly set a floor on total mana apply last. -/
structure OptionalCostPrice where
  chosen : ResourceCost
  fallback : ResourceCost := {}
  deriving DecidableEq, Repr

structure CostSchedule where
  alternatives : List ResourceCost := []
  mandatory : ResourceCost := {}
  optional : List OptionalCostPrice := []
  reductions : List ManaSymbol := []
  minimum : Nat := 0
  deriving DecidableEq, Repr

def CostSchedule.ofChanges (changes : List CostAdjustment) : CostSchedule :=
  changes.foldl (init := {}) fun plan change =>
    if let some price := change.optionalPrice? then
      let fallback := match change with | .revealOrPay _ cost => cost | _ => {}
      {plan with optional := plan.optional ++ [⟨price, fallback⟩]}
    else match change with
      | .alternative price | .alternativeReveal _ price => {plan with alternatives := plan.alternatives ++ [price]}
      | .additional price _ => {plan with mandatory := plan.mandatory.plus price}
      | .loyalty _ | .additionalMove .. | .additionalReveal .. | .revealOrPay .. | .spellTap .. => plan
      | .increase mana => {plan with mandatory := plan.mandatory.plus {mana}}
      | .reduce symbol => {plan with reductions := plan.reductions ++ [symbol]}
      | .minimumMana n => {plan with minimum := max plan.minimum n}

def CostSchedule.total? (schedule : CostSchedule) (base : Option ResourceCost) (maySubstitute : Bool)
    (choices : CostChoices) : Option ResourceCost := do
  let price ← match choices.alternative with
    | none => base
    | some i => do guard maySubstitute; schedule.alternatives[i]?
  guard (decide choices.additions.Nodup)
  let fallback := schedule.optional.zipIdx.foldl (fun acc (price, i) =>
    if choices.additions.contains i then acc else acc.plus price.fallback) {}
  let price ← choices.additions.foldlM (init := price.plus schedule.mandatory) fun acc i => do
    return acc.plus (← schedule.optional[i]?).chosen
  let price := price.plus fallback
  let mana ← price.mana.reduceSymbols? schedule.reductions choices.reductionHalves
  return {price with mana := {mana with generic := max mana.generic (schedule.minimum - mana.exact.length)}}

theorem CostSchedule.unpayable (s : CostSchedule) (choices : CostChoices) (h : choices.alternative = none) (allow : Bool) :
    s.total? none allow choices = none := by simp [CostSchedule.total?, h]

/-- The finite set of cost announcements for a castability query. Mana and
life availability are checked against the resulting total by the legalizer. -/
def CostSchedule.announcements (s : CostSchedule) (allow : Bool) : List CostChoices := Id.run do
  let alternatives := [none] ++ (if allow then (List.range s.alternatives.length).map some else [])
  let additions := (List.range s.optional.length).foldr (fun i subsets => subsets ++ subsets.map (i :: ·)) [[]]
  let halves := s.reductions.foldr (fun symbol tails => match symbol.reductionParts with
    | [_] => tails | parts => parts.flatMap fun part => tails.map (part :: ·)) [[]]
  return alternatives.flatMap fun alt => additions.flatMap fun opts => halves.map fun hs => {alternative := alt, additions := opts, reductionHalves := hs}

/-- Read cost-changing text on the announced board. A spell's own cost text
can function on the stack, including when the spell is a permanent spell. -/
def Situation.costAdjustments [DecidableEq α] (v : Situation α) (book : Rulebook α) (subject : CostSubject)
    (object : Object α) (targets : List Target := []) : List CostOccurrence :=
  v.board.flatMap fun source => source.values.face.abilities.zipIdx.flatMap fun (ability,index) => Id.run do
    let ownSpell := subject == .spell && source.ref == object.ref
    let ordinary := source.activeText? book ability
    let text := ordinary <|> (if ownSpell then source.activeText? book ability .stack else none)
    let some (.staticRules rules) := text | return []
    return rules.costRules.zipIdx.filterMap fun (rule,i) =>
      if (rule.subject == subject || (rule.subject == .activatedAbility && (subject != .spell))) &&
          (match rule.change with
           | .loyalty _ => subject == .loyaltyAbility
           | .spellTap .. => subject == .spell
           | _ => true) && rule.players.includes source.controllerOrOwner v.actor &&
          (!rule.onlySelf || source.ref == object.ref) && (ordinary.isSome || rule.onlySelf) &&
          rule.sourceCondition.matches v.board source && rule.objects.matches v.board object &&
          rule.targeting.all (fun f => targets.any fun | .object r => (v.board.lookup r).any (f.matches v.board) | _ => false) then
        let change := match rule.change with
          | .reduce .variable => .reduce (.single (.generic (if source.zone == .stack then source.card.announcedX else 0)))
          | other => other
        some ⟨⟨source.ref,index,i⟩, change⟩
      else none

def declareCost? (changes : List CostOccurrence) (base : Option ResourceCost) (allowAlternative : Bool)
    (choices : CostChoices) (spending := ManaSpending.asProduced) : Option CostDeclaration := do
  if changes.isEmpty then
    guard (choices.alternative.isNone && choices.additions.isEmpty && choices.reductionHalves.isEmpty)
    return {base, adjustments := [], choices, total := ← base, spending}
  let total ← (CostSchedule.ofChanges (changes.map CostOccurrence.change)).total? base allowAlternative choices
  return {base, adjustments := changes, choices, total, spending}

/-- Query the exact occurrence even if an identical optional cost was
supplied by another source, or the source has since changed zones. -/
def CostDeclaration.paidAdditional (d : CostDeclaration) (origin : CostOrigin) : Bool :=
  d.chosenAdjustments.any fun occurrence => occurrence.origin == origin && match occurrence.change with
    | .additional .. | .additionalMove .. | .additionalReveal .. | .revealOrPay .. | .spellTap .. => true
    | _ => false

/-- CR 118.14. As-though spending changes which units the payer may
spend, while the spell's locked cost still records its actual colors. -/
def ManaSpending.units (mode : ManaSpending) (mana : Cost) : Cost :=
  match mode with
  | .asProduced => mana
  | .anyColor => {exact := mana.exact.filter (· == .colorless), generic := mana.generic + mana.exact.countP (· != .colorless)}
  | .anyType => {generic := mana.exact.length + mana.generic}

def CostDeclaration.manaToSpend (d : CostDeclaration) : Cost := d.spending.units d.total.mana

/-- A global spending permission is consulted on the current battlefield,
including during a resolving payment or a special action. -/
def Board.spendableMana [DecidableEq α] (board : Board α) (book : Rulebook α) (p : Player) (mana : Cost) : Cost :=
  if mana.exact.isEmpty then mana else
  let allowed := board.flatMap fun o => o.values.face.abilities.flatMap fun a => match o.activeText? book a with
    | some (.staticRules rules) => rules.manaSpending.filterMap fun (who,mode) =>
      if who.includes o.controllerOrOwner p then some mode else none
    | _ => []
  let mode : ManaSpending := if allowed.contains .anyType then .anyType else if allowed.contains .anyColor then .anyColor else .asProduced
  mode.units mana

/-- CR 202.1a and 601.2b. Resolve the printed symbols before applying
additional costs and reductions. The outer option rejects invalid choices.
The inner option represents an absent, ordinarily unpayable mana cost. -/
def CastPrice.announcedBase? (price : CastPrice) (printed : Option PrintedManaCost)
    (choices : CostChoices) (additionBindsX := false) : Option (Option ResourceCost) := do
  if (price == .printed && choices.alternative.isNone) || price == .manaCostAsAlternative then
    if let some cost := printed then
      return some (← cost.payment? choices.x choices.symbolPayments additionBindsX)
  -- CR 107.3b. If the printed cost has X and is skipped, an additional
  -- cost alone cannot override zero. A variable alternative binds its own X.
  let externalX := additionBindsX && !printed.any (·.symbols.contains .variable)
  if let .alternative cost := price then
    return some (← cost.payment? choices.x choices.symbolPayments externalX)
  guard ((choices.x == 0 || externalX) && choices.symbolPayments.isEmpty)
  -- Retain the ordinary fixed price when an alternative replaces it.
  return price.resources? (printed.bind fun cost => if cost.symbols.isEmpty then some cost.toCost else none)

/-- Complete an unspecified payment choice for each ambiguous symbol.
An explicit list is passed through for the proposal validator to check. -/
def CostChoices.withSymbolPayments (choices : CostChoices) (symbols : List ManaSymbol) : List CostChoices :=
  (completeSymbolPayments choices.x symbols choices.symbolPayments).map fun ps => {choices with symbolPayments := ps}

def CastPrice.symbolChoices (price : CastPrice) (cost : Option PrintedManaCost)
    (choices : CostChoices) : List CostChoices :=
  match price with
  | .alternative resource => choices.withSymbolPayments resource.mana.symbols
  | .manaCostAsAlternative => choices.withSymbolPayments ((cost.map (·.symbols)).getD [])
  | .printed => if choices.alternative.isNone then choices.withSymbolPayments ((cost.map (·.symbols)).getD []) else [choices]
  | .withoutManaCost => [choices]

private def SpellAdditionPrice.changes? (price : SpellAdditionPrice) (x : Nat) (symbols : List SymbolPayment)
    (key : Option SpellAdditionKey := none) : Option (List CostAdjustment) := do
  let resources ← price.resources.payment? x symbols true
  return .additional resources :: (price.moves.map .additionalMove ++
    price.taps.map (fun group => .spellTap {group, addition := key}) ++
    price.reveals.map .additionalReveal)

def Situation.spellCost? [DecidableEq α] (v : Situation α) (book : Rulebook α) (spell : Object α)
    (price : CastPrice) (choices : CostChoices) (spending := ManaSpending.asProduced)
    (proposalOnly := false) : Option CostDeclaration := do
  let splices := spell.card.splices
  guard (spell.card.spellAdditions == choices.spellAdditions &&
    splices.map SplicedText.choice == choices.splices && choices.activationCostOrder.isEmpty)
  let additions ← spell.bindSpellAdditions? book choices.spellAdditions
  let additionBindsX := additions.any (fun (_, addition, _) => addition.price.resources.mana.symbols.contains .variable) ||
    splices.any (·.price.resources.mana.symbols.contains .variable)
  let base ← price.announcedBase? spell.values.face.cost choices additionBindsX
  let text ← spell.selectedSpell? book
  let added ← additions.mapM fun (i, addition, symbols) =>
    (addition.price.changes? choices.x symbols (some addition.key)).map (·.map (i, ·))
  let priced := added.flatten.zipIdx.map fun ((ability, change), rule) =>
    CostOccurrence.mk ⟨spell.ref, ability, rule⟩ change
  let spliceCosts ← splices.mapM fun splice => do
    let changes ← splice.price.changes? choices.x splice.choice.symbols
    return changes.zipIdx.map fun (change, rule) =>
      CostOccurrence.mk ⟨splice.choice.card,splice.choice.ability,rule⟩ change
  let targets := match spell.card.place with | .stack _ ts => ts | _ => []
  let harmonize ← spell.harmonizeCostOccurrences? v.board v.actor choices
  let changes := harmonize ++ spell.graveyardCostOccurrences ++ spell.stackAlternativeCostOccurrences ++
    text.costs ++ priced ++ spliceCosts.flatten ++ v.costAdjustments book .spell spell targets
  let declared ← declareCost? changes (if proposalOnly then some (base.getD {}) else base) (price == .printed) choices spending
  if !(proposalOnly && choices.zonePayments.isEmpty) then
    guard (ZoneCost.bindPayments? declared.zoneCosts spell.ref choices.zonePayments).isSome
  if !(proposalOnly && choices.spellTapPayments.isEmpty) then
    guard (SpellTapCost.bindPayments? declared.tapCosts choices.spellTapPayments).isSome
  if !(proposalOnly && choices.revealPayments.isEmpty) then
    guard (RevealCost.bindPayments? declared.revealCosts spell.ref choices.revealPayments).isSome
  return declared

/-- Determine the announced mana obligation only when its life component can
be paid. No resources are spent while checking a proposal. -/
def Situation.fundableSpellMana? [DecidableEq α] (v : Situation α) (book : Rulebook α) (spell : Object α)
    (price : CastPrice) (choices : CostChoices) (spending := ManaSpending.asProduced) : Option Cost := do
  let declared ← v.spellCost? book spell price choices spending
  guard (payLife? book v.game v.actor declared.total.life).isSome
  return v.board.spendableMana book v.actor declared.manaToSpend

/-- CR 107.3h. Read the specified object's mana cost, using its own X on
the stack. A missing mana cost is unpayable under CR 118.6. -/
def Object.manaCostToPay? (o : Object α) : Option BoundCost :=
  o.values.face.cost.map fun mana =>
    .resources {mana} (if o.zone == .stack then o.card.announcedX else 0)

theorem Object.manaCostToPay_iff (o : Object α) (bound : BoundCost) :
    o.manaCostToPay? = some bound ↔ ∃ mana, o.values.face.cost = some mana ∧
      bound = .resources {mana} (if o.zone = .stack then o.card.announcedX else 0) := by
  simp only [manaCostToPay?, Option.map_eq_some_iff, beq_iff_eq]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- CR 702.24a. A single price represents every occurrence. In particular,
repetition preserves individual symbol choices and zone payment components. -/
def BoundCost.repeat (n : Nat) (cost : BoundCost) : BoundCost :=
  if n == 0 then .resources {} else if n == 1 then cost else match cost with
  | .resources price x => .resources (price.repeat n) x
  | .mill recipient amount => .mill recipient (n * amount)
  | .draw recipient amount => .draw recipient (n * amount)
  | .gainLife source recipient amount repetitions => .gainLife source recipient amount (n * repetitions)
  | .removeCounters holder kind amount => .removeCounters holder kind (n * amount)
  | .zonePayments source costs => .zonePayments source (List.replicate n costs).flatten
  | .sacrifice object => .zonePayments object (List.replicate n (.source .sacrifice))

def ResolutionCost.bind? (origin : StackObject α) (targets : TargetBindings slots) (s : State α)
    (cost : ResolutionCost slots) (chosen : Option StickerId := none) : Option BoundCost := match cost with
  | .resources price x => some (.resources price (x.eval s origin targets chosen).toNat)
  | .manaCostOf object => (object.information? s origin targets).bind Object.manaCostToPay?
  | .mill who n => do return .mill (← who.resolve s origin targets) n
  | .draw who n => do return .draw (← who.resolve s origin targets) n
  | .gainLife who n => do return .gainLife origin.sourceRef (← who.resolve s origin targets) n
  | .removeCounters object kind amount => do
    return .removeCounters (.object (← object.reference? s origin targets).ref) kind amount
  | .zonePayments costs => some (.zonePayments origin.sourceRef costs)
  | .repeated cost count => do
    let n := (count.eval s origin targets chosen).toNat
    if n == 0 then return .resources {}
    return (← cost.bind? origin targets s chosen).repeat n
  | .sacrificeSource => some (.sacrifice origin.sourceRef)
  | .sacrificeTarget slot => (slot.read targets).map BoundCost.sacrifice

/-- CR 603.12a. A zero-repetition election accepts an empty price but does
not pay the repeated cost. An ordinary price of zero still counts as paid. -/
def ResolutionCost.hasPayments (origin : StackObject α) (targets : TargetBindings slots)
    (s : State α) (chosen : Option StickerId) : ResolutionCost slots → Bool
  | .repeated cost count => 0 < (count.eval s origin targets chosen).toNat &&
    cost.hasPayments origin targets s chosen
  | _ => true

def BoundCost.requiresPaymentChoice : BoundCost → Bool
  | .resources .. | .zonePayments .. => true
  | .mill .. | .draw .. | .gainLife .. | .removeCounters .. | .sacrifice _ => false

/-- Pay a resolution cost that requires no choice of mana. The payment result
records whether it was possible to start paying, independently of any triggers. -/
def BoundCost.payFixed? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (cost : BoundCost) (origin : Option (StackObject α) := none) : Option (State α) := match cost with
  | .resources price x => do
    let fixed ← price.payment? x [] true
    guard (fixed.mana == {})
    payLife? book s p fixed.life
  | .mill recipient n => do
    guard (s.canMill recipient n)
    if let some item := origin then return (beginMill book s item [recipient] n).1
    let board := s.board
    let selected := millSelection book board [recipient] n
    guard ((graveyardOrders s.active board selected).isEmpty)
    return finishMill book s selected []
  | .draw recipient n => do
    guard (s.permitsDrawCount book recipient n)
    return drawFor book s [recipient] n
  | .gainLife source recipient n repetitions =>
    (List.range repetitions).foldlM (init := s) fun st _ => do
      let board := st.board
      guard (board.permitsLifeChange book recipient n)
      return changeLifeOn book board st source recipient n
  | .removeCounters holder kind amount => removeExactCounters? book s p holder kind amount
  | .zonePayments .. => none
  | .sacrifice r => do
    let obj ← s.board.lookup r
    guard (obj.zone == .battlefield && obj.values.controller == some p)
    return sacrificePermanents book s p [r]

end Qedh
