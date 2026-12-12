import Qedh.Rules.CR401Library

namespace Qedh

/-- CR 101.4, 401.4, 404.3. One group per destination and owner.
Only actual card arrivals require ordering after replacements. -/
def zoneMoveOrders (active : Player) (moves : List PlannedZoneMove) : List ZoneMoveOrder :=
  (duelSeating.apnap active).flatMap fun p =>
    [OrderedZone.library, .graveyard].filterMap fun zone =>
      let place := match zone with | .library => Place.library | .graveyard => .graveyard
      let cards := (moves.filter fun m => m.owner == p && m.destination == place && m.isCard).map (·.object)
      if cards.length < 2 then none else some ⟨p, zone, cards⟩

def PendingZoneMoves.options (batch : PendingZoneMoves) (p : Player) (zone : OrderedZone) : List Ref :=
  ((batch.pending.find? fun order => order.owner == p && order.zone == zone).map (·.objects)).getD []

/-- CR 101.4c. The current owner can answer either outstanding order.
They complete both choices before the next player answers. -/
def PendingZoneMoves.answer? (batch : PendingZoneMoves) (p : Player)
    (zone : OrderedZone) (order : List Ref) : Option PendingZoneMoves := do
  let first ← batch.pending.head?
  guard (first.owner == p)
  let assigned ← batch.pending.find? fun option => option.owner == p && option.zone == zone
  guard (decide (order.Perm assigned.objects))
  return {batch with pending := batch.pending.erase assigned, ordered := batch.ordered ++ [{assigned with objects := order}]}

def continueZoneMoves [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (batch : PendingZoneMoves) : State α × List Ref :=
  match batch.pending with
  | [] =>
    let assigned := (zoneMoveOrders s.active batch.moves).filterMap fun asked =>
      batch.ordered.find? fun answer => answer.owner == asked.owner && answer.zone == asked.zone
    commitZoneMoves book s batch.moves (assigned.flatMap (·.objects)) batch.libraryPosition
  | first :: _ => ({s with resolutionPrompt := some ⟨first.owner, .zoneMoveOrder batch, origin, []⟩}, [])

def startZoneMoves [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (requests : List (Ref × Place)) (position : LibraryPosition Nat) (body : SelectionBody) :
    State α × List Ref :=
  let moves := s.planZoneMoves s.board requests
  continueZoneMoves book s origin ⟨moves, position, zoneMoveOrders s.active moves, [], body⟩

end Qedh
