import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Connive
open Cards

set_option maxRecDepth 6500

private def r (slot : Nat) : Ref := ⟨slot,0⟩

private def card (face : Face Text) (owner : Player) (place : Place) (position := 0) : Card Text :=
  {printed := face, owner, place, position}

private def spell (action : Instruction []) : Card Text :=
  card {name := "Connive spell", types := [.instant], abilities := [.text (.spell {instructions := [action]})]}
    .one (.stack .one)

private def enchant (rules : StaticRules) : Card Text :=
  card {name := "Draw rule", types := [.enchantment], abilities := [.text (.staticRules rules)]}
    .one (.battlefield .one)

private def watcher : Card Text :=
  card {name := "Connive watcher", types := [.enchantment], abilities :=
    [.text (.triggered (.connives .everyone (.matching (.hasType .creature))) {})]}
    .one (.battlefield .one)

private def events (s : State Text) : List ConniveEvent := s.waiting.filterMap fun a =>
  match a.origin with | .trigger _ (.connived e) _ => some e | _ => none

private def resolve (s : State Text) (first : Player := .one) : Option (State Text) :=
  replay book s [.act first .pass, .act first.opponent .pass]

private def initial (amount : Nat) (cards : List (Card Text)) : State Text :=
  {cards := [spell (.connive (.one (.specific (r 1))) (.constant amount)),
    card grizzlyBears .one (.battlefield .one),watcher] ++ cards}

theorem choose_from_hand_after_draw : (do
    let offer ← resolve (initial 1 [card forest .one .hand, card grizzlyBears .one .library])
    guard (offer.drawsThisTurn.one == 1 && (events offer).isEmpty &&
      offer.resolutionOffer? book == some ⟨some .one,.selectObject [(r 4).next,r 3]⟩)
    let land ← play? book offer (.selectObject .one (r 3))
    let nonland ← play? book offer (.selectObject .one (r 4).next)
    return events land == [⟨r 1,.one,1,0⟩] && events nonland == [⟨r 1,.one,1,1⟩] &&
      (land.board.lookup (r 1)).any (·.card.counters.isEmpty) &&
      (nonland.board.lookup (r 1)).any (·.card.counters == [.plusOne]) &&
      (land.board.lookup (r 3).next).any (·.zone == .graveyard .one) &&
      (nonland.board.lookup (r 4).next.next).any (·.zone == .graveyard .one)) = some true := by decide +kernel

/-- CR 701.50d and 404.3. All draws precede the exact group choice. The
graveyard order is collected before either card moves or counters are placed. -/
theorem group_discard_and_order : (do
    let offer ← resolve (initial 2 [card forest .one .hand, card grizzlyBears .one .library,
      card grizzlyBears .one .library 1])
    let a := (r 4).next
    let b := (r 5).next
    guard (offer.drawsThisTurn.one == 2 &&
      offer.resolutionOffer? book == some ⟨some .one,.selectObjects ⟨[b,a,r 3],2⟩⟩ &&
      (play? book offer (.selectObjects .one [a,a])).isNone &&
      (play? book offer (.selectObjects .one [a])).isNone &&
      (play? book offer (.selectObjects .one [a,r 1])).isNone &&
      (play? book offer (.selectObjects .two [a,b])).isNone)
    let order ← play? book offer (.selectObjects .one [a,b])
    guard (order.resolutionOffer? book == some ⟨some .one,.orderGraveyard [b,a]⟩ &&
      (events order).isEmpty && (order.board.lookup a).any (·.zone == .hand .one) &&
      (order.board.lookup (r 1)).any (·.card.counters.isEmpty))
    let completed ← play? book order (.orderGraveyard .one [b,a])
    let discarded := ((completed.board.inZone (.graveyard .one)).map Object.ref).filter ([a.next,b.next].contains ·)
    return events completed == [⟨r 1,.one,2,2⟩] &&
      (completed.board.lookup (r 1)).any (·.card.counters == [.plusOne,.plusOne]) &&
      discarded == [b.next,a.next]) =
    some true := by decide +kernel

#guard (do
  let offer ← resolve (initial 2 [card forest .one .hand, card grizzlyBears .one .library,
    card grizzlyBears .one .library 1])
  let restored ← (XMage.roundTripState offer).toOption
  let order ← play? book restored (.selectObjects .one [(r 4).next,(r 5).next])
  let restoredOrder ← (XMage.roundTripState order).toOption
  return restored == offer && restoredOrder == order) == some true

theorem zero_and_impossible : (do
    let zero ← resolve (initial 0 [card forest .one .library])
    let prevented ← resolve (initial 2 [enchant {drawLimits := [(.everyone,0)]}])
    return (events zero).isEmpty && zero.library .one == [r 3] &&
      events prevented == [⟨r 1,.one,2,0⟩] && prevented.drawsThisTurn.one == 0 &&
      !prevented.failedDraw.one && (prevented.board.lookup (r 1)).any (·.card.counters.isEmpty)) =
    some true := by decide +kernel

theorem draws_with_a_short_hand : (do
    let completed ← resolve (initial 2 [card grizzlyBears .one .hand])
    return completed.failedDraw.one && completed.resolutionPrompt.isNone &&
      events completed == [⟨r 1,.one,2,1⟩] &&
      (completed.board.lookup (r 3).next).any (·.zone == .graveyard .one) &&
      (completed.board.lookup (r 1)).any (·.card.counters == [.plusOne])) = some true := by decide +kernel

theorem draw_replacement_before_discard : (do
    let replacement := enchant {drawReplacements := [{instead := [.putTopIntoHand .drawer]}]}
    let offer ← resolve (initial 1 [card forest .one .hand, card grizzlyBears .one .library,
      replacement, replacement])
    let pick : DrawRuleId := ⟨r 5,0,0⟩
    guard (offer.resolutionOffer? book == some ⟨some .one,.chooseDrawReplacement [pick,⟨r 6,0,0⟩]⟩)
    let hand ← play? book offer (.chooseDrawReplacement .one pick)
    guard (hand.drawsThisTurn.one == 0 && (events hand).isEmpty &&
      hand.resolutionOffer? book == some ⟨some .one,.selectObject [(r 4).next,r 3]⟩)
    let completed ← play? book hand (.selectObject .one (r 4).next)
    return events completed == [⟨r 1,.one,1,1⟩]) = some true := by decide +kernel

theorem discarded_card_exiled_face_up : (do
    let face : Face Text := {
      name := "Exile discarded cards"
      types := [.enchantment]
      abilities := [.exileInsteadOfGraveyard {fromZone := some .hand}]}
    let replacement := card face .one (.battlefield .one)
    let done ← resolve (initial 1 [card grizzlyBears .one .library, replacement])
    return (done.board.lookup (r 3).next.next).any (·.zone.kind == .exile) &&
      events done == [⟨r 1,.one,1,1⟩] && (done.board.lookup (r 1)).any (·.card.counters == [.plusOne])) =
    some true := by decide +kernel

theorem hidden_discard_characteristics :
    let s := initial 1 [card grizzlyBears .one .hand]
    countDiscardedNonlands s s.board [⟨r 3,.one,.library .one⟩] = 0 := by decide

/-- A departed source still connives. Its scoped trigger announces its
own target after the discarded card has moved. -/
theorem departed_source_reflexive : (do
    let action : Instruction [] := .reflexive (.connive .source) (.connives .controller .thisObject) true
      [.object (.both (.inZone .battlefield) (.neg (.hasType .land)))] (.returnToHand (.target ⟨0,rfl⟩))
    let source := {grizzlyBears with abilities := [.text (.triggered .selfEnters {instructions := [action]})]}
    let before : State Text := {cards := [card source .one (.battlefield .one),
      card grizzlyBears .two (.battlefield .two),card forest .one .hand,card grizzlyBears .one .library]}
    let triggered := recordEvent book before (.enteredBattlefield (r 0))
    let stacked ← play? book triggered (.stackTriggers .one [.plain 0])
    let ask ← resolve (stacked.applyPhasing book [r 0] [])
    guard (ask.waiting.isEmpty && ask.resolutionOffer? book == some ⟨some .one,.selectObject [(r 3).next,r 2]⟩)
    let done ← play? book ask (.selectObject .one (r 3).next)
    let [bounce] := done.waiting | none
    guard (events done == [⟨r 0,.one,1,1⟩] && bounce.delayed.isSome &&
      (done.board.lookup (r 3).next.next).any (·.zone == .graveyard .one))
    let ready ← play? book done (.stackTriggers .one [.plain bounce.id [.object (r 1)]])
    let bounced ← resolve ready
    let returned := bounced.applyPhasing book [] [r 0]
    return (returned.board.lookup (r 1).next).any (·.zone == .hand .two) &&
      (returned.board.lookup (r 0)).any (·.card.counters.isEmpty)) = some true := by decide +kernel

/-- CR 701.50b,c. The active player can choose a departed permanent.
Its previous controller draws and discards before the next permanent acts. -/
theorem simultaneous_with_departed_permanent : (do
    let action : Instruction [] := .withSelection (.permanents (.hasType .creature)) .all
      (.sequence (.exileObjects (.one (.specific (r 1)))) (.connive (.bound .boundObjects)))
    let before : State Text := {active := .two, window := .priority .two, cards := [spell action,
      card grizzlyBears .one (.battlefield .two),card grizzlyBears .two (.battlefield .two),
      card grizzlyBears .one (.battlefield .one),watcher,
      card grizzlyBears .two .library,card forest .two .library 1,card grizzlyBears .one .library]}
    let offer ← resolve before .two
    guard (offer.resolutionOffer? book == some ⟨some .two,.selectObject [r 1,r 2]⟩ &&
      (play? book offer (.selectObject .one (r 3))).isNone)
    let done ← play? book offer (.selectObject .two (r 1))
    let first ← done.waiting.head?
    return events done == [⟨r 1,.two,1,1⟩,⟨r 2,.two,1,0⟩,⟨r 3,.one,1,1⟩] &&
      (first.lastKnown.lookup (r 1)).any (·.values.controller == some .two) &&
      (done.board.lookup (r 1).next).any (fun o => o.zone.kind == .exile && o.card.counters.isEmpty) &&
      (done.board.lookup (r 2)).any (·.card.counters.isEmpty) &&
      (done.board.lookup (r 3)).any (·.card.counters == [.plusOne])) = some true := by decide +kernel

end Qedh.Tests.Connive
