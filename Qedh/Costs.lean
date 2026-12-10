import Qedh.Types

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

/-- One zone-changing payment. Discard and sacrifice carry their usual event
meaning. An exile payment specifies the zone from which the object must come. -/
inductive ZoneCostAction | sacrifice | discard | exileFrom (zone : ZoneKind)
  deriving DecidableEq, Repr

inductive ZoneCost
  | source (action : ZoneCostAction)
  | choose (action : ZoneCostAction) (objects : ObjectFilter)
  deriving DecidableEq, Repr

inductive CostAdjustment
  | additional (cost : ResourceCost) (optional : Bool := false)
  | additionalZone (action : ZoneCostAction) (objects : ObjectFilter)
  | alternative (cost : ResourceCost)
  | loyalty (delta : Int)
  | increase (mana : Cost) | reduce (symbol : ManaSymbol) | minimumMana (amount : Nat)
  deriving DecidableEq, Repr

inductive CostSubject | spell | activatedAbility | loyaltyAbility | equipAbility | crewAbility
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

/-- The receipt is produced by an actual transition. Its component index
identifies the printed cost independently of the chosen payment order. -/
structure PaidZoneChange where
  component : Nat
  action : ZoneCostAction
  object : Ref
  fromZone : Zone
  destination : Zone
  deriving DecidableEq, Repr

def PaidZoneChange.identity? (paid : PaidZoneChange) : PaymentIdentity → Option Ref
  | .before => some paid.object
  | .after => if paid.destination.isPublic then some paid.object.next else none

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
  deriving DecidableEq, Repr

/-- The printed components precede mandatory additions imposed by active cost rules. -/
def CostDeclaration.zoneCosts (d : CostDeclaration) (printed : List ZoneCost := []) : List ZoneCost :=
  printed ++ d.adjustments.filterMap fun occurrence => match occurrence.change with
    | .additionalZone action objects => some (.choose action objects)
    | _ => none

def CostDeclaration.paymentIdentity? (d : CostDeclaration) (component : Nat) (which : PaymentIdentity) : Option Ref := do
  (← d.zoneChanges.find? (·.component == component)).identity? which

/-- CR 606.5. A single signed total is locked before paying any loyalty counters. -/
def CostDeclaration.loyaltyCost (d : CostDeclaration) (symbol : LoyaltySymbol) : Int :=
  symbol.eval d.choices.x + (d.adjustments.filterMap fun a => match a.change with
    | .loyalty delta => some delta | _ => none).sum

end Qedh
