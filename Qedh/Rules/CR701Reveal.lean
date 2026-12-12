import Qedh.Rules.CR603Events

namespace Qedh

/-- CR 701.20. Reveal the live physical cards in one instruction, once per
card. All reveal triggers use the same pre-instruction board. A later reveal
is a new event, including when the first reveal already triggered an ability. -/
def revealCards [DecidableEq α] (book : Rulebook α) (s : State α) (who : Player) (refs : List Ref) : State α :=
  let b := s.board
  let cards := refs.eraseDups.filter fun r => (b.lookup r).any (·.card.kind == .card)
  recordEventBatchOn book b s (cards.map (.revealed who))

/-- CR 701.20b. Every physical slot retains its card, generation, zone and
position for every reveal, regardless of which triggers it creates. -/
theorem revealCards_preserves_cards [DecidableEq α] (book : Rulebook α) (s : State α)
    (p : Player) (refs : List Ref) : (revealCards book s p refs).cards = s.cards :=
  rfl

/-- A live card generates its reveal event even if earlier reveals are
waiting to trigger or resolve. Prior occurrences remain in the queue. -/
theorem reveal_single_live [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (live : s.board.lookup r = some o) (card : o.card.kind = .card) :
    revealCards book s p [r] = recordEvent book s (.revealed p r) := by
  simp [revealCards,live,card,recordEvent,recordEventOn,List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]

/-- CR 701.20a,e. Make the disclosure available before emitting any
reveal event. The relevant text owns its lifetime, including suspensions. -/
def beginInspection [DecidableEq α] (book : Rulebook α) (s : State α) (item : StackId)
    (audience : InspectionAudience) (actor : Player) (refs : List Ref) : State α × Nat :=
  let id := s.inspections.foldl (fun next scope => max next (scope.id + 1)) 0
  let opened := {s with inspections := ⟨id, item, audience, refs⟩ :: s.inspections}
  let shown := if audience == .everyone then revealCards book opened actor refs else opened
  (shown, id)

def State.finishInspection (s : State α) (id : Nat) : State α :=
  {s with inspections := s.inspections.filter (·.id != id)}

def State.finishInspections (s : State α) (item : StackId) : State α :=
  {s with inspections := s.inspections.filter (·.item != item)}

/-- A player's view of a card under the ordinary public and hand rules or
an inspection grant. Other private procedures supply their own views. -/
def State.inspectionView? (s : State α) (viewer : Player) (r : Ref) : Option (Object α) := do
  let o ← s.board.lookup r
  let looked := s.inspections.any fun scope => scope.audience == .player viewer && scope.cards.contains r
  guard (o.zone.isPublic || o.zone == .hand viewer || (s.outcome.isNone && (s.hasRevealGrant r || looked)))
  return o

/-- CR 602.2a, 701.20a. The source stays revealed while its activation
remains on the stack and the revealed incarnation still exists in its zone. -/
def State.revealedByActivations (s : State α) : List Ref :=
  let board := s.board
  (s.stackAbilities.flatMap fun entry => match entry.ability.origin with
    | .activation .. => entry.revealedCards.filter fun r =>
      (board.lookup r).any (fun o => o.card.kind == .card && !o.zone.isPublic)
    | _ => []).eraseDups

end Qedh
