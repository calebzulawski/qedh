import Qedh.Rules.CR701Actions

namespace Qedh

structure BoundZoneCost where
  component : Nat
  cost : ZoneCost
  object : Ref
  deriving DecidableEq, Repr

def ZoneCost.action : ZoneCost → ZoneCostAction
  | .source action | .choose action _ => action

/-- Bind an explicitly ordered payment to each printed component exactly once.
A source-only cost has a canonical answer even when the move omits it. -/
def ZoneCost.bindPayments? (costs : List ZoneCost) (source : Ref) (answers : List (Nat × Ref)) :
    Option (List BoundZoneCost) := do
  let choices ← if answers.isEmpty then costs.zipIdx.mapM fun (cost,i) => do
    let .source _ := cost | none
    return (i,source)
    else pure answers
  guard (choices.length == costs.length && decide (choices.map Prod.fst).Nodup)
  choices.mapM fun (i,r) => do
    let spec ← costs[i]?
    if let .source _ := spec then guard (source == r)
    return ⟨i,spec,r⟩

def BoundZoneCost.accepts (bound : BoundZoneCost) (board : Board α) (payer : Player) (o : Object α) : Bool :=
  let eligible := match bound.cost with | .source _ => true | .choose _ f => f.matches board o
  eligible && match bound.cost.action with
  | .sacrifice => o.zone == .battlefield && o.values.controller == some payer
  | .discard => o.zone == .hand payer && o.card.kind == .card
  | .exileFrom zone => o.zone.kind == zone && o.controllerOrOwner == payer

/-- Materialize the receipt from the observed next generation. This check
also rejects a prohibited move that left the object in its old incarnation. -/
def BoundZoneCost.receipt? (bound : BoundZoneCost) (old : Object α) (after : State α) : Option PaidZoneChange := do
  let result ← after.board.lookup old.ref.next
  return ⟨bound.component,bound.cost.action,old.ref,old.zone,result.zone⟩

theorem BoundZoneCost.public_receipt (bound : BoundZoneCost) (old : Object α) (after : State α) (r : Ref) :
    ((bound.receipt? old after).bind (·.identity? .after)) = some r ↔
      old.ref.next = r ∧ ∃ o, after.board.lookup old.ref.next = some o ∧ o.zone.isPublic = true := by
  rw [← State.publicSuccessor_iff]
  cases found : after.board.lookup old.ref.next <;> simp [receipt?,State.publicSuccessor?,found,PaidZoneChange.identity?]

/-- Pay against the current board. The physical successor supplies the actual
destination, including a replacement. The previous object supplies the LKI. -/
def BoundZoneCost.pay? [DecidableEq α] (book : Rulebook α) (s : State α) (payer : Player)
    (bound : BoundZoneCost) : Option (State α × PaidZoneChange × Object α) := do
  let before := s.board
  let old ← before.lookup bound.object
  guard (bound.accepts before payer old)
  let moved := match bound.cost.action with
    | .sacrifice => sacrificePermanents book s payer [old.ref]
    | .discard => s.discardCard old.ref book
    | .exileFrom _ => recordDeparture book before (s.moveToTop old.ref .exile (before := some before)) old.ref
  return (moved, ← bound.receipt? old moved, old)

/-- CR 400.7j. Payment names a new object only in its first public destination. -/
theorem PaidZoneChange.public_identity_iff (paid : PaidZoneChange) (r : Ref) :
    paid.identity? .after = some r ↔ paid.destination.isPublic = true ∧ paid.object.next = r := by
  cases h : paid.destination.isPublic <;> simp [identity?,h]

def CostDeclaration.recordZonePayment (locked : CostDeclaration) (receipt : PaidZoneChange) :=
  {locked with zoneChanges := locked.zoneChanges ++ [receipt]}

/-- Publish against the current entry. A previous payment or a triggered
ability may already have changed the state since the cost was locked. -/
def State.recordZonePayment? (s : State α) (id : StackId) (receipt : PaidZoneChange)
    (old : Object α) : Option (State α) := do
  match id with
  | .ability id =>
    let entry ← s.stackAbilities.find? (·.ability.id == id)
    let locked ← entry.ability.declaredCost
    let a := if old.zone.isPublic then entry.ability.rememberObject old else entry.ability
    let a := {a with declaredCost := some (locked.recordZonePayment receipt)}
    return {s with stackAbilities := s.stackAbilities.map fun e => if e.ability.id == id then {e with ability := a} else e}
  | .spell spell =>
    let o ← s.board.lookup spell
    guard (o.zone == .stack)
    let locked ← o.card.declaredCost
    let objects := s.paymentObjects spell
    let objects := if old.zone.isPublic then old :: objects.filter (·.ref != old.ref) else objects
    let successor := (receipt.identity? .after).bind s.board.lookup
    let s := s.setPaymentObjects spell (successor.toList ++ objects)
    return s.edit spell fun c => {c with declaredCost := some (locked.recordZonePayment receipt)}

/-- CR 118.8, 400.7j, 601.2h, 602.2b. Each component uses the position left
by its predecessor. An unpayable component yields no transition. -/
def payZoneCosts? [DecidableEq α] (book : Rulebook α) (s : State α) (payer : Player)
    (id : StackId) (costs : List BoundZoneCost) : Option (State α) :=
  costs.foldlM (init := s) fun st bound => do
    let (next,receipt,old) ← bound.pay? book st payer
    next.recordZonePayment? id receipt old

abbrev payActivationZoneCosts? [DecidableEq α] (book : Rulebook α) (s : State α) (payer : Player)
    (id : Nat) (costs : List BoundZoneCost) := payZoneCosts? book s payer (.ability id) costs

end Qedh
