import Qedh.Rules.CR603Events
import Qedh.Rules.CR102Players

namespace Qedh

/-- CR 404.3. Zone-change effects and triggers use the same original board
regardless of the order chosen for the resulting graveyard piles. -/
def moveGroupToGraveyard (s : State α) (before : Board α) (leaving topFirst : List Ref) : State α :=
  let chosen := topFirst.eraseDups.filter leaving.contains
  let order := leaving.filter (!chosen.contains ·) ++ chosen.reverse
  order.foldl (fun st r => st.moveToTop r .graveyard (before := some before)) s

def graveyardOrders (active : Player) (board : Board α) (leaving : List Ref) : List (Player × List Ref) :=
  (duelSeating.apnap active).filterMap fun owner =>
    let cards := leaving.filter fun r => (board.lookup r).any fun o =>
      o.card.owner == owner && o.card.kind == .card && board.graveyardDestination r == .graveyard
    if cards.length ≥ 2 then some (owner, cards) else none

inductive GraveyardBatch | mill | discard (cause : DiscardCause)
  deriving DecidableEq, Repr

def GraveyardBatch.event (batch : GraveyardBatch) (owner : Player) (cards : List CardDeparture) : GameEvent :=
  match batch with
  | .mill => .cardsMilled owner cards
  | .discard cause => .cardsDiscarded owner cards cause

/-- Discard and mill both move a group and report the cards each owner actually
moved. Their event retains the prior identity and the destination after replacements. -/
def moveAndRecordByOwnerReporting [DecidableEq α] (book : Rulebook α) (s : State α) (before : Board α)
    (leaving topFirst : List Ref) (batch : GraveyardBatch) : State α × List CardDeparture := Id.run do
  if leaving.isEmpty then return (s, [])
  let moved := moveGroupToGraveyard s before leaving topFirst
  let receipts := leaving.filterMap fun r => do
    let now ← moved.cards[r.slot]?
    guard (!now.ceased && now.generation == r.next.generation)
    return CardDeparture.mk r now.owner (now.place.zone now.owner)
  let events := (duelSeating.apnap s.active).filterMap fun p =>
    let cards := receipts.filter (·.owner == p)
    if cards.isEmpty then none else some (batch.event p cards)
  let observed := match batch with
    | .mill => moved
    | .discard _ => receipts.foldl (fun st receipt =>
        st.edit receipt.card.next fun c => {c with discardedOn := some s.turn}) moved
  let after := recordCardDepartures book s observed leaving
  return (recordEventBatchOn book after.board after events before, receipts)

def moveAndRecordByOwner [DecidableEq α] (book : Rulebook α) (s : State α) (before : Board α)
    (leaving topFirst : List Ref) (batch : GraveyardBatch) : State α :=
  (moveAndRecordByOwnerReporting book s before leaving topFirst batch).1

end Qedh
