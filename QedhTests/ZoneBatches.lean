import Qedh.Play
import QedhTests.XMage.Snapshot

namespace Qedh.Tests.ZoneBatches

open Cards

private def r (slot : Nat) : Ref := ⟨slot, 0⟩

private def spell (op : Instruction []) : Card Text :=
  {printed := {name := "Group move", types := [.instant], abilities := [.text (.spell {instructions := [op]})]}
   owner := .one, place := .stack .one}

private def resolve (cards : List (Card Text)) (op : Instruction []) : Option (State Text) :=
  replay book {cards := spell op :: cards} [.act .one .pass, .act .two .pass]

private def card (p : Player) (place : Place) (position : Nat := 0) : Card Text :=
  {printed := forest, owner := p, place, position}

private def ids (s : State Text) (zone : Zone) : List Ref :=
  (s.board.inZone zone).map Object.ref

private def mixedMove : Instruction [] :=
  .moveGroups [
    (.cardsIn .hand .controller (.refs [r 1, r 2]), .ownersLibrary),
    (.cardsIn .hand .controller (.refs [r 3, r 4]), .ownersGraveyard),
    (.wholeZone (.fixed (.hand .two)), .ownersGraveyard)] (.belowTop (.constant 1))

private def mixedPosition : Option (State Text) :=
  resolve [
    card .one .hand, card .one .hand, card .one .hand, card .one .hand, card .two .hand,
    card .two .hand, card .one .library, card .one .library 1] mixedMove

set_option maxRecDepth 6500 in
/-- CR 101.4c, 401.4, 404.3. The active player can answer either of their
orders first. The nonactive player then orders their group. No move
commits until all three choices have been made. -/
theorem ordered_destinations_commit_together : (do
    let first ← mixedPosition
    guard (Play.decision first book == .resolution (some .one) (.orderZoneMoves [r 1, r 2] [r 3, r 4]) &&
      (play? book first (.orderGraveyard .two [r 5, r 6])).isNone &&
      (play? book first (.orderGraveyard .one [r 3, r 3])).isNone)
    let second ← play? book first (.orderGraveyard .one [r 4, r 3])
    guard (second.cards == first.cards && Play.decision second book == .orderLibrary .one [r 1, r 2])
    let third ← play? book second (.orderLibrary .one [r 2, r 1])
    guard (third.cards == first.cards && Play.decision third book == .orderGraveyard .two [r 5, r 6])
    let after ← play? book third (.orderGraveyard .two [r 6, r 5])
    let alternate ← play? book first (.orderLibrary .one [r 2, r 1])
    let alternate ← play? book alternate (.orderGraveyard .one [r 4, r 3])
    let alternate ← play? book alternate (.orderGraveyard .two [r 6, r 5])
    return after == alternate && after.library .one == [r 7, (r 2).next, (r 1).next, r 8] &&
      ids after (.graveyard .one) == [(r 0).next, (r 4).next, (r 3).next] &&
      ids after (.graveyard .two) == [(r 6).next, (r 5).next]) = some true := by decide +kernel

private def factOrFiction : Instruction [] :=
  .withRevealed .controller (.topOfLibrary .controller (.constant 5)) fun top =>
    .bindPiles top (.opponentOf .controller) (.constant 2) fun groups =>
      .choosePile groups .controller <|
        let piles := groups.weaken .numberResult
        let index := NumberExpr.bound .boundNumber
        .moveGroups [(.pile piles index, .ownersHand), (.pile piles index true, .ownersGraveyard)]

set_option maxRecDepth 6500 in
/-- CR 700.3c, 121.5. The printed example keeps both piles in the
library through the graveyard order choice. Moving cards into the hand
does not count as drawing them. -/
theorem fact_or_fiction_moves_both_piles : (do
    let first ← resolve ((List.range 6).map (fun i => card .one .library i)) factOrFiction
    let split ← play? book first (.dividePiles .two [[r 2, r 4], [r 1, r 3, r 5]])
    let chosen ← play? book split (.chooseNumber .one 0)
    guard (Play.decision chosen book == .orderGraveyard .one [r 1, r 3, r 5] &&
      chosen.library .one == [r 1, r 2, r 3, r 4, r 5, r 6] &&
      [r 1, r 2, r 3, r 4, r 5].all (fun ref => (chosen.inspectionView? .two ref).isSome) &&
      (chosen.inspectionView? .two (r 6)).isNone)
    let done ← play? book chosen (.orderGraveyard .one [r 5, r 1, r 3])
    return done.library .one == [r 6] && decide ((ids done (.hand .one)).Perm [(r 4).next, (r 2).next]) &&
      ids done (.graveyard .one) == [(r 0).next, (r 5).next, (r 1).next, (r 3).next] &&
      done.drawsThisTurn.one == 0 && done.inspections.isEmpty) = some true := by decide +kernel

/-- CR 400.12. Selecting an entire zone includes exactly its cards. -/
theorem whole_zone_contains_exactly_its_cards (board : Board α) (zone : Zone) (ref : Ref) :
    ref ∈ board.zoneCards zone ↔
      ∃ o ∈ board, o.zone = zone ∧ o.card.kind = .card ∧ o.ref = ref := by
  simp [Board.zoneCards, Board.inZone, List.mem_map, List.mem_filter, (orderedBy_perm _ _).mem_iff, and_assoc]

set_option maxRecDepth 6500 in
/-- CR 400.12. Shuffling the hand into the library selects every card in
that hand and leaves the opponent's hand intact. The referee orders the
post-move library, including its preexisting card. -/
theorem shuffle_an_entire_zone : (do
    let pending ← resolve [card .one .hand, card .one .hand, card .two .hand, card .one .library]
      (.shuffleLibrary .controller .controller (.shuffleIn (.wholeZone .actorsHand)))
    guard (Play.decision pending book == .resolution none (.shuffleOutcome .one) &&
      ids pending (.hand .one) == [] && ids pending (.hand .two) == [r 3] &&
      (play? book pending (.shuffleOutcome [r 2, r 4, (r 1).next])).isNone)
    let after ← play? book pending (.shuffleOutcome [(r 2).next, r 4, (r 1).next])
    return after.library .one == [(r 2).next, r 4, (r 1).next] && after.drawsThisTurn.one == 0) =
    some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 400.7, 614.4. A replacement still applies to this event when its
source leaves in the same batch. A trigger checks the entire result, and
a proposed reference that only becomes live during the batch does not move. -/
theorem replacement_and_triggers_see_the_whole_event : (do
    let replacement : Card Text := {
      printed := {name := "Replacement", types := [.enchantment], abilities := [
        .exileInsteadOfGraveyard {owner := .opponents, object := .hasType .creature}]}
      place := .battlefield .one, owner := .one}
    let creatures := fun p => ({printed := grizzlyBears, owner := p, place := .battlefield p} : Card Text)
    let check := RuleCondition.both (.matches (.specific (r 2).next) (.inZone .exile))
      (.matches (.specific (r 3).next) (.inZone (.graveyard .one)))
    let watcher := {card .one (.battlefield .one) with printed := {forest with abilities := [
      .text (.triggered (.leavesBattlefield (.ref (r 1)) (some .hand)) {} (some check))]}}
    let done ← resolve [replacement, creatures .two, creatures .one, watcher] (.moveGroups [
      (.one (.specific (r 1)), .ownersHand), (.permanents (.hasType .creature), .ownersGraveyard),
      (.one (.specific (r 2).next), .ownersHand)])
    return done.resolutionPrompt.isNone && done.waiting.map (·.source) == [r 4] &&
      (done.board.lookup (r 2).next).any (·.zone == .exile) &&
      (done.board.lookup (r 3).next).any (·.zone == .graveyard .one)) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 400.7j. A suspended group move binds exactly its public successors.
A later move of those objects makes the original binding stale. -/
theorem result_group_survives_ordering : (do
    let op : Instruction [] := .withZoneMoves [
      (.cardsIn .hand .controller (.refs [r 1, r 2]), .ownersGraveyard),
      (.one (.specific (r 3)), .ownersLibrary)] <|
        .sequence (.returnToHand (.bound .boundObjects)) (.exileObjects (.bound .boundObjects))
    let first ← resolve [card .one .hand, card .one .hand, card .one .hand] op
    let done ← play? book first (.orderGraveyard .one [r 2, r 1])
    return [(r 2).next.next, (r 1).next.next].all (fun ref =>
      (done.board.lookup ref).any (·.zone == .hand .one)) &&
      done.library .one == [(r 3).next] && ids done .exile == []) = some true := by decide +kernel

#guard (do
  let first ← mixedPosition
  let second ← play? book first (.orderLibrary .one [r 2, r 1])
  let saved ← (XMage.roundTripState second).toOption
  guard (saved == second)
  let third ← play? book saved (.orderGraveyard .one [r 4, r 3])
  let after ← play? book third (.orderGraveyard .two [r 5, r 6])
  return after.library .one == [r 7, (r 2).next, (r 1).next, r 8]) == some true

end Qedh.Tests.ZoneBatches
