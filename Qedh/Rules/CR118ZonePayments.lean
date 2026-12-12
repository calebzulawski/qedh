import Qedh.Rules.CR701Actions

namespace Qedh

structure BoundZoneCost where
  component : Nat
  cost : ZoneCost
  object : Ref
  deriving DecidableEq, Repr

def ZoneCost.action : ZoneCost → ZoneCostAction
  | .source action | .choose action _ | .chooseOther action _ => action

def ZoneCost.allowsObject (cost : ZoneCost) (source object : Ref) : Bool :=
  match cost with
  | .source _ => source == object
  | .chooseOther .. => source != object
  | .choose .. => true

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
    guard (spec.allowsObject source r)
    return ⟨i,spec,r⟩

def BoundZoneCost.accepts (bound : BoundZoneCost) (board : Board α) (payer : Player) (o : Object α) : Bool :=
  let eligible := match bound.cost with
    | .source _ => true
    | .choose _ f | .chooseOther _ f => f.matches board o
  eligible && match bound.cost.action with
  | .sacrifice => o.zone == .battlefield && o.values.controller == some payer
  | .discard | .cycle => o.zone == .hand payer && o.card.kind == .card
  | .exileFrom zone => o.zone.kind == zone && o.controllerOrOwner == payer
  | .returnToHand _ => o.zone == .battlefield && o.values.controller == some payer

/-- CR 702.196b. Check the restriction on the object being returned,
including one supplied by an Aura attached to it. -/
def Object.canBeBeamedUp [DecidableEq α] (o : Object α) (book : Rulebook α) (board : Board α) : Bool :=
  !board.any fun source => source.values.face.abilities.any fun ability => match source.activeText? book ability with
    | some (.staticRules rules) => rules.prohibitions.any fun
      | .beamUp .self => source.ref == o.ref
      | .beamUp .bearer => source.card.attachedTo == some o.ref
      | .beamUp (.matching objects) => objects.matches board o
      | _ => false
    | _ => false

private def BoundZoneCost.returnCondition [DecidableEq α] (bound : BoundZoneCost) (book : Rulebook α)
    (s : State α) (board : Board α) (payer : Player) (old : Object α) : Bool :=
  match bound.cost.action with
  | .returnToHand .unblockedAttacker => (combatant board payer old.ref).isSome &&
      s.blockStatus? old.ref == some .unblocked
  | .returnToHand .beamUp => old.canBeBeamedUp book board
  | _ => true

/-- Materialize the receipt from the observed next generation. This check
also rejects a prohibited move that left the object in its old incarnation. -/
def BoundZoneCost.receipt? (bound : BoundZoneCost) (old : Object α) (after : State α) : Option PaidZoneChange := do
  let result ← after.board.lookup old.ref.next
  return ⟨bound.component,bound.cost.action,old.ref,old.zone,result.zone,none⟩

theorem BoundZoneCost.public_receipt (bound : BoundZoneCost) (old : Object α) (after : State α) (r : Ref) :
    ((bound.receipt? old after).bind (·.identity? .after)) = some r ↔
      old.ref.next = r ∧ ∃ o, after.board.lookup old.ref.next = some o ∧ o.zone.isPublic = true := by
  rw [← State.publicSuccessor_iff]
  cases found : after.board.lookup old.ref.next <;> simp [receipt?,State.publicSuccessor?,found,PaidZoneChange.identity?]

/-- Pay against the current board. The physical successor supplies the actual
destination, including a replacement. The previous object supplies the LKI. -/
def BoundZoneCost.pay? [DecidableEq α] (book : Rulebook α) (s : State α) (payer : Player)
    (bound : BoundZoneCost) (cycling : Option Nat := none) : Option (State α × PaidZoneChange × Object α) := do
  let before := s.board
  let old ← before.lookup bound.object
  guard (bound.accepts before payer old && bound.returnCondition book s before payer old)
  let moved := match bound.cost.action with
    | .sacrifice => sacrificePermanents book s payer [old.ref]
    | .discard => s.discardCard old.ref book
    | .cycle => cycling.elim s fun id => s.discardTogether book [old.ref] (cause := .cycling id)
    | .exileFrom _ => recordDeparture book before (s.moveToTop old.ref .exile (before := some before)) old.ref
    | .returnToHand _ => returnToHandTogether book s [old.ref]
  let receipt ← bound.receipt? old moved
  let returned := match bound.cost.action with
    | .returnToHand _ => some (ReturnedPermanent.mk old.manaValue (defendingTarget s before old.ref))
    | _ => none
  return (moved, {receipt with returned}, old)

/-- CR 118.3, 118.10. A resolving zone price is one payment. Bind every
component before carrying out the moves. A later failure returns no state. -/
def payResolvingZoneCosts? [DecidableEq α] (book : Rulebook α) (s : State α)
    (payer : Player) (source : Ref) (costs : List ZoneCost) (answers : List (Nat × Ref)) : Option (State α) := do
  let bound ← ZoneCost.bindPayments? costs source answers
  bound.foldlM (init := s) fun st component => do
    let (next, _, _) ← component.pay? book st payer
    return st.observeGameTransition next book

private def hasZonePaymentOrder [DecidableEq α] (book : Rulebook α) (payer : Player) (source : Ref) :
    Nat → State α → List (ZoneCost × Nat) → Bool
  | 0, _, remaining => remaining.isEmpty
  | steps + 1, s, remaining =>
    let board := s.board
    remaining.isEmpty || remaining.any fun (cost, index) =>
      let options := match cost with
        | .source _ => [source]
        | .choose .. | .chooseOther .. => (board.filter fun (o : Object α) =>
          cost.allowsObject source o.ref &&
          (BoundZoneCost.mk index cost o.ref).accepts board payer o).map Object.ref
      options.any fun object =>
        ((BoundZoneCost.mk index cost object).pay? book s payer).any fun (next, _, _) =>
          hasZonePaymentOrder book payer source steps (s.observeGameTransition next book)
            (remaining.filter (·.2 != index))

/-- A mandatory resolving price can be declined only when no ordering
of its component payments is possible. Each search branch is a pure state. -/
def canPayResolvingZoneCosts [DecidableEq α] (book : Rulebook α) (s : State α)
    (payer : Player) (source : Ref) (costs : List ZoneCost) : Bool :=
  hasZonePaymentOrder book payer source costs.length s costs.zipIdx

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
    let cycling := match id,bound.cost with
      | .ability aid, .source .cycle => do
        let entry ← st.stackAbilities.find? (·.ability.id == aid)
        let .activation cost _ := entry.ability.origin | none
        if cost.zoneCosts.contains (.source .cycle) then some aid else none
      | _,_ => none
    let (next,receipt,old) ← bound.pay? book st payer cycling
    next.recordZonePayment? id receipt old

abbrev payActivationZoneCosts? [DecidableEq α] (book : Rulebook α) (s : State α) (payer : Player)
    (id : Nat) (costs : List BoundZoneCost) := payZoneCosts? book s payer (.ability id) costs

end Qedh
