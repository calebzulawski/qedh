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

end Qedh
