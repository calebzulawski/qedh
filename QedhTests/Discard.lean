import Qedh.Play
import Qedh.Cards

namespace Qedh.Tests.Discard
open Cards

private def r (slot : Nat) : Ref := ⟨slot,0⟩
private def card (face : Face Text) (place : Place) (owner := Player.one) : Card Text :=
  {printed := face, place, owner}
private def spell (ops : List (Instruction [])) : Card Text := card
  {name := "Spell", types := [.sorcery], abilities := [.text (.spell {instructions := ops})]} (.stack .one)
private def observer := card
  {name := "Discard observer", types := [.enchantment],
   abilities := [.text (.triggered (.discards .everyone .oneOrMore) {})]} (.battlefield .one)
private def facts (s : State Text) := s.waiting.filterMap fun a => match a.origin with
  | .trigger _ (.cardsDiscarded p cards _) _ => some (p, cards.map CardDeparture.card)
  | _ => none

/-- CR 603.8 and 704.4, printed examples. Maro survives the transient empty
hand while the empty-hand trigger waits and later resolves. -/
theorem maro_survives_resolution : (do
    let discard : Instruction [] := .discardCards (.hands .controller)
    let empty := RuleCondition.neg (.atLeast (.handSize .controller) (.constant 1))
    let stateWatcher := card {
      name := "Empty-hand observer", types := [.enchantment]
      abilities := [.text (.triggered (.state empty) {instructions := [.drawCards .controller 1]})]
    } (.battlefield .one)
    let maro : Face Text := {
      name := "Maro", types := [.creature], subtypes := [.classified .creature "Elemental"],
      cost := some {generic := 2, exact := [.colored .green,.colored .green]}, stats := some ⟨0,0⟩,
      starred := [.power,.toughness], abilities := [.defineStats (.both (.count .hand (.ownedBy .controller) .isCard))]}
    let s : State Text := {
      cards := [card maro (.battlefield .one), card forest .hand,
        spell [.sequence discard (.drawCards .controller 7)], observer, stateWatcher] ++
        List.replicate 8 (card forest .library)}
    let top ← s.stack.head?
    let resolving := {s.beginDurations book top with window := .resolving}
    let emptyHand := discard.apply book resolving top ⟨[],rfl⟩
    guard ((emptyHand.board.lookup (r 0)).bind Object.creatureStats == some ⟨0,0⟩ &&
      pending emptyHand book == [.die (r 0) .zeroToughness] &&
      (play? book emptyHand (.stateBased [])).isNone && facts emptyHand == [(.one,[r 1])])
    let done ← replay book s [.act .one .pass,.act .two .pass]
    let [discarded, stateTrigger] := done.waiting | none
    let .stateTrigger condition occurrence none := stateTrigger.origin | none
    guard (stateTrigger.source == r 4 && condition == empty && occurrence.original == stateTrigger.id &&
      done.stack.isEmpty && (done.board.lookup (r 0)).bind Object.creatureStats == some ⟨7,7⟩ &&
      done.drawsThisTurn.one == 7 && (pending done book).isEmpty && facts done == facts emptyHand &&
      done.priorityCheckpoint? book == some (.stackTriggers .one))
    let final ← replay book done [.stackTriggers .one [.plain discarded.id, .plain stateTrigger.id],
      .act .one .pass, .act .two .pass]
    return final.waiting.isEmpty && final.drawsThisTurn.one == 8 &&
      (final.board.lookup (r 0)).bind Object.creatureStats == some ⟨8,8⟩) = some true := by decide +kernel

/-- CR 101.4, 404.3, 603.2c. Both owners order their graveyards before any
card moves. A "one or more" observer sees one occurrence per discarding player. -/
theorem both_players_discard : (do
    let hand := fun p => card forest .hand p
    let s : State Text := {active := .two, window := .priority .two, cards := [
      spell [.discardCards (.hands .eachPlayer)], hand .one, hand .one, hand .two, hand .two, observer]}
    let first ← replay book s [.act .two .pass,.act .one .pass]
    guard ((play? book first (.orderGraveyard .one [r 2,r 1])).isNone &&
      (play? book first (.orderGraveyard .two [r 3,r 3])).isNone)
    let second ← play? book first (.orderGraveyard .two [r 4,r 3])
    guard (second.waiting.isEmpty && (second.board.handCards .two).length == 2 &&
      (second.board.handCards .one).length == 2)
    let done ← play? book second (.orderGraveyard .one [r 1,r 2])
    return (done.board.inZone (.graveyard .one)).map (·.ref.slot) == [0,1,2] &&
      (done.board.inZone (.graveyard .two)).map (·.ref.slot) == [4,3] &&
      facts done == [(.two,[r 3,r 4]),(.one,[r 1,r 2])]) = some true := by decide +kernel

/-- CR 514.1. Every legal cleanup discard belongs to the active player and
selects exactly the excess, with distinct references to cards in that hand. -/
theorem legal_cleanup_discard [DecidableEq α] (rules : Rulebook α) (s : State α)
    (p : Player) (refs : List Ref) (legal : Legal rules s p (.discard refs)) :
    s.step = .cleanup ∧ s.active = p ∧ refs.Nodup ∧
    refs.length = s.board.excessHandCards rules p (s.baseMaximumHandSize p) ∧
    ∀ r ∈ refs, ((s.board.handCards p).lookup r).isSome = true := by
  obtain ⟨_, step, actor, _, distinct, count, hand⟩ := legal.2.2.2
  exact ⟨step, actor.symm, distinct, count, List.all_eq_true.mp hand⟩

/-- CR 514.3a. Discarding to the maximum hand size as a turn-based action
queues the same grouped event and opens the exceptional cleanup checkpoint. -/
theorem cleanup_discard : (do
    let s : State Text := {
      window := .turnAction, step := .cleanup, baseMaximumHandSize := .both 0,
      cards := [observer,card forest .hand,card forest .hand]}
    let t ← play? book s (.act .one (.discard [r 1,r 2]))
    return t.step == .cleanup && t.turn == s.turn && (t.board.handCards .one).isEmpty &&
      facts t == [(.one,[r 1,r 2])] && t.priorityCheckpoint? book == some (.stackTriggers .one)) =
    some true := by decide +kernel

end Qedh.Tests.Discard
