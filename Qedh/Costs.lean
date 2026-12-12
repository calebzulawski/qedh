import Qedh.Targets

namespace Qedh

/-- Mana and life components of one price, after symbol choices. -/
structure ResourceCost where
  mana : Cost := {}
  life : Nat := 0
  deriving DecidableEq, Repr

/-- A price before the payer chooses among the alternatives on its mana symbols. -/
structure ResourcePrice where
  mana : PrintedManaCost := {}
  life : Nat := 0
  deriving DecidableEq, Repr

instance : Coe ResourceCost ResourcePrice := ⟨fun price => ⟨price.mana, price.life⟩⟩

/-- A player's declared X and the ordered payments for ambiguous mana symbols. -/
structure ManaCostChoice where
  x : Nat := 0
  symbols : List SymbolPayment := []
  deriving DecidableEq, Repr

/-- CR 508.1g–j, 509.1d–f. One indexed charge of the declaration.
Zone components are indexed within that charge, in the payer's chosen order. -/
structure CombatCostChoice extends ManaCostChoice where
  charge : Nat
  zonePayments : List (Nat × Ref) := []
  deriving DecidableEq, Repr

/-- CR 508.1j, 509.1f. A position in the payment order, after the total has
been locked. A zone component retains its printed index within its charge. -/
inductive CombatPaymentPart | mana | life (charge : Nat) | zone (charge component : Nat)
  deriving DecidableEq, Repr

def Cost.plus (a b : Cost) : Cost := ⟨a.exact ++ b.exact, a.generic + b.generic⟩

def ResourceCost.plus (a b : ResourceCost) : ResourceCost := ⟨a.mana.plus b.mana, a.life + b.life⟩

/-- Keep a separate occurrence of every symbol that has a payment choice. -/
def ResourcePrice.repeat (price : ResourcePrice) (n : Nat) : ResourcePrice :=
  { mana := {
      exact := (List.replicate n price.mana.exact).flatten
      generic := n * price.mana.generic
      symbols := (List.replicate n price.mana.symbols).flatten }
    life := n * price.life }

inductive ManaSpending | asProduced | anyColor | anyType
  deriving DecidableEq, Repr

/-- CR 107.7. The sign belongs to the symbol. A −X uses the announcement of this activation. -/
inductive LoyaltySymbol | fixed (delta : Int) | minusX
  deriving DecidableEq, Repr

instance (n : Nat) : OfNat LoyaltySymbol n := ⟨.fixed n⟩
instance : Coe Int LoyaltySymbol := ⟨.fixed⟩

def LoyaltySymbol.eval (x : Nat) : LoyaltySymbol → Int
  | .fixed delta => delta | .minusX => -(x : Int)

inductive LoyaltyDirection | up | down | neutral
  deriving DecidableEq, Repr

def LoyaltySymbol.direction : LoyaltySymbol → LoyaltyDirection
  | .fixed delta => if delta > 0 then .up else if delta < 0 then .down else .neutral
  | .minusX => .down

def LoyaltySymbol.inscription : LoyaltySymbol → String
  | .fixed delta => signedDecimal delta
  | .minusX => "-X"

inductive ReturnCostKind | ordinary | unblockedAttacker | beamUp
  deriving DecidableEq, Repr

/-- One zone-changing payment, with its required origin and action. -/
inductive ZoneCostAction | sacrifice | discard | cycle | exileFrom (zone : ZoneKind)
  | returnToHand (kind : ReturnCostKind := .ordinary)
  deriving DecidableEq, Repr

inductive ZoneCost
  | source (action : ZoneCostAction)
  | choose (action : ZoneCostAction) (objects : ObjectFilter)
  | chooseOther (action : ZoneCostAction) (objects : ObjectFilter)
  deriving DecidableEq, Repr

/-- A reveal can name a quantity of eligible cards or the entire eligible group. -/
inductive RevealQuantity
  | count (range : TargetRange)
  | all
  deriving DecidableEq, Repr

/-- CR 701.20a. A reveal payment discloses physical cards in their current zone. -/
inductive RevealCost
  | source (zone : ZoneKind := .hand)
  | choose (objects : ObjectFilter) (quantity : RevealQuantity := .count (.exactly 1))
      (zone : ZoneKind := .hand) (whose : RelativePlayers := .controller)
  deriving DecidableEq, Repr

/-- A simultaneous tap cost. Power is signed until the threshold comparison. -/
structure TapGroupCost where
  objects : ObjectFilter
  minimumPower : Option Nat := none
  otherThanSource : Bool := false
  count : TargetRange := {}
  sharesColorWithSource : Bool := false
  deriving DecidableEq, Repr

/-- An identifier is local to a spell's text. Each linked cost has its own
identifier, including when two printed costs have the same price. -/
inductive SpellAdditionKey
  | kicker (id : Nat) | bargain (id : Nat) | buyback (id : Nat)
  | conspire (id : Nat) | teamwork (id : Nat)
  deriving DecidableEq, Repr

structure SpellTapCost where
  group : TapGroupCost
  addition : Option SpellAdditionKey := none
  deriving DecidableEq, Repr

structure SpellTapCause where
  payer : Player
  spell : Ref
  component : Nat
  addition : Option SpellAdditionKey
  deriving DecidableEq, Repr

structure SpellAdditionPrice where
  resources : ResourcePrice := {}
  moves : List ZoneCost := []
  taps : List TapGroupCost := []
  reveals : List RevealCost := []
  deriving DecidableEq, Repr

inductive SpellAddition
  | kicker (id : Nat) (price : SpellAdditionPrice) (repeatable : Bool := false)
  | bargain (id : Nat)
  | buyback (id : Nat) (price : SpellAdditionPrice)
  | conspire (id : Nat)
  | teamwork (id : Nat) (power : Nat)
  deriving DecidableEq, Repr

/-- Each entry announces one payment, including each repetition of multikicker. -/
structure SpellAdditionChoice where
  key : SpellAdditionKey
  symbols : List SymbolPayment := []
  deriving DecidableEq, Repr

/-- CR 702.47b. The order of these choices is the order of the added text. -/
structure SpliceChoice where
  card : Ref
  ability : Nat
  symbols : List SymbolPayment := []
  deriving DecidableEq, Repr

inductive SpellAdditionCount
  | kicked | specific (key : SpellAdditionKey)
  deriving DecidableEq, Repr

structure SpellAdditionTest where
  cost : SpellAdditionCount
  paid : Bool := true
  deriving DecidableEq, Repr

inductive CostAdjustment
  | additional (cost : ResourceCost) (optional : Bool := false)
  | additionalMove (cost : ZoneCost) (optional : Bool := false)
  | additionalReveal (cost : RevealCost) (optional : Bool := false)
  | revealOrPay (cost : RevealCost) (fallback : ResourceCost)
  | spellTap (cost : SpellTapCost) (optional : Bool := false)
  | alternative (cost : ResourceCost)
  | alternativeReveal (cost : RevealCost) (resources : ResourceCost := {})
  | loyalty (delta : Int)
  | increase (mana : Cost) | reduce (symbol : ManaSymbol) | minimumMana (amount : Nat)
  deriving DecidableEq, Repr

def CostAdjustment.additionalZone (action : ZoneCostAction) (objects : ObjectFilter)
    (optional : Bool := false) : CostAdjustment :=
  .additionalMove (.choose action objects) optional

def CostAdjustment.optionalPrice? : CostAdjustment → Option ResourceCost
  | .additional price true => some price
  | .additionalMove _ true | .additionalReveal _ true | .revealOrPay .. | .spellTap _ true => some {}
  | _ => none

def CostAdjustment.alternativePrice? : CostAdjustment → Option ResourceCost
  | .alternative price | .alternativeReveal _ price => some price
  | _ => none

inductive CostSubject | spell | activatedAbility | loyaltyAbility | equipAbility | crewAbility | cyclingAbility
  deriving DecidableEq, Repr

/-- A static ability can modify its own cost or a class of spells or abilities.
For an activation, the object being tested is the ability's source. -/
structure CostRule where
  change : CostAdjustment
  subject : CostSubject := .spell
  players : RelativePlayers := .everyone
  objects : ObjectFilter := .any
  sourceCondition : ObjectFilter := .any
  targeting : Option ObjectFilter := none
  onlySelf : Bool := false
  deriving DecidableEq, Repr

structure CostOrigin where
  source : Ref
  ability : Nat
  rule : Nat
  deriving DecidableEq, Repr

structure CostOccurrence where
  origin : CostOrigin
  change : CostAdjustment
  deriving DecidableEq, Repr

inductive PaymentIdentity | before | after
  deriving DecidableEq, Repr

structure ReturnedPermanent where
  manaValue : Nat
  defender : Option Target
  deriving DecidableEq, Repr

/-- The receipt is produced by an actual transition. Its component index
identifies the printed cost independently of the chosen payment order. -/
structure PaidZoneChange where
  component : Nat
  action : ZoneCostAction
  object : Ref
  fromZone : Zone
  destination : Zone
  returned : Option ReturnedPermanent := none
  deriving DecidableEq, Repr

def PaidZoneChange.identity? (paid : PaidZoneChange) : PaymentIdentity → Option Ref
  | .before => some paid.object
  | .after => if paid.destination.isPublic then some paid.object.next else none

/-- CR 702.51, 702.66, 702.126. Each choice pays for one mana in the locked
cost. A convoking creature can pay generic mana or a chosen color it has. -/
inductive ManaSubstitution
  | convoke (creature : Ref) (color : Option Color := none)
  | delve (card : Ref)
  | improvise (artifact : Ref)
  deriving DecidableEq, Repr

def ManaSubstitution.object : ManaSubstitution → Ref
  | .convoke r _ | .delve r | .improvise r => r

structure PaidManaSubstitution where
  choice : ManaSubstitution
  arrival : Option Ref := none
  deriving DecidableEq, Repr

structure PaidTapGroup where
  component : Nat
  members : List Ref
  deriving DecidableEq, Repr

/-- A receipt keeps the exact incarnations disclosed at this payment step. -/
structure PaidRevealGroup where
  component : Nat
  cards : List Ref
  deriving DecidableEq, Repr

/-- CR 601.2h. Indices name occurrences in the locked costs. -/
inductive SpellPaymentPart | mana | life | zone (component : Nat) | tap (component : Nat) | reveal (component : Nat)
  deriving DecidableEq, Repr

/-- Nonmana components still due after the activation's mana window. -/
inductive ActivationPaymentPart
  | life | untap | counter (component : Nat) | zone (component : Nat) | reveal (component : Nat)
  deriving DecidableEq, Repr

/-- Indices refer to alternatives and optional additions, respectively, in
the locked declaration. Each hybrid reduction names the chosen half. -/
structure CostChoices where
  alternative : Option Nat := none
  additions : List Nat := []
  reductionHalves : List ManaComponent := []
  tappedForCost : List Ref := []
  x : Nat := 0
  symbolPayments : List SymbolPayment := []
  /-- Chosen payment order, with a declared component index and object for each move. -/
  zonePayments : List (Nat × Ref) := []
  spellAdditions : List SpellAdditionChoice := []
  splices : List SpliceChoice := []
  spellTapPayments : List (Nat × List Ref) := []
  revealPayments : List (Nat × List Ref) := []
  activationCostOrder : List ActivationPaymentPart := []
  deriving DecidableEq, Repr

/-- Choices announced while casting or activating. Counts distinguish multiple
variable target declarations. Cost calculation only consumes the cost choices. -/
structure AnnouncementChoices extends CostChoices where
  targetCounts : List Nat := []
  divisions : List TargetDivision := []
  deriving DecidableEq, Repr

instance : Coe CostChoices AnnouncementChoices := ⟨fun costs => {toCostChoices := costs}⟩

structure CostDeclaration where
  base : Option ResourceCost
  adjustments : List CostOccurrence
  choices : CostChoices
  total : ResourceCost
  spending : ManaSpending := .asProduced
  zoneChanges : List PaidZoneChange := []
  manaSubstitutions : List PaidManaSubstitution := []
  tapPayments : List PaidTapGroup := []
  revealPayments : List PaidRevealGroup := []
  deriving DecidableEq, Repr

def CostDeclaration.convoked (d : CostDeclaration) : List Ref :=
  d.manaSubstitutions.filterMap fun paid => match paid.choice with
    | .convoke creature _ => some creature
    | _ => none

/-- Optional costs share a single index space. -/
def CostDeclaration.chosenAdjustments (d : CostDeclaration) : List CostOccurrence := Id.run do
  let mut optional := 0
  let mut selected := []
  for occurrence in d.adjustments do
    if occurrence.change.optionalPrice?.isSome then
      if d.choices.additions.contains optional then selected := occurrence :: selected
      optional := optional + 1
    else selected := occurrence :: selected
  return selected.reverse

/-- The printed components precede additions imposed by active cost rules. -/
def CostDeclaration.zoneCosts (d : CostDeclaration) (printed : List ZoneCost := []) : List ZoneCost :=
  printed ++ d.chosenAdjustments.filterMap fun occurrence => match occurrence.change with
    | .additionalMove cost _ => some cost
    | _ => none

def CostDeclaration.tapCosts (d : CostDeclaration) : List SpellTapCost :=
  d.chosenAdjustments.filterMap fun occurrence => match occurrence.change with
    | .spellTap cost _ => some cost
    | _ => none

def CostDeclaration.revealCosts (d : CostDeclaration) (printed : List RevealCost := []) : List RevealCost :=
  let alternatives := d.adjustments.filter (·.change.alternativePrice?.isSome)
  let alternate := d.choices.alternative.bind (fun i => alternatives[i]?) |>.bind fun occurrence =>
    match occurrence.change with
    | .alternativeReveal cost _ => some cost
    | _ => none
  printed ++ alternate.toList ++ d.chosenAdjustments.filterMap fun occurrence => match occurrence.change with
    | .additionalReveal cost _ | .revealOrPay cost _ => some cost
    | _ => none

def CostDeclaration.paymentIdentity? (d : CostDeclaration) (component : Nat) (which : PaymentIdentity) : Option Ref := do
  (← d.zoneChanges.find? (·.component == component)).identity? which

/-- CR 606.5. A single signed total is locked before paying any loyalty counters. -/
def CostDeclaration.loyaltyCost (d : CostDeclaration) (symbol : LoyaltySymbol) : Int :=
  symbol.eval d.choices.x + (d.adjustments.filterMap fun a => match a.change with
    | .loyalty delta => some delta | _ => none).sum

end Qedh
