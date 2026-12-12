import Qedh.Play
import QedhTests.XMage.Snapshot

namespace Qedh.Tests.ZoneArrivals

open Cards

private def r (slot : Nat) : Ref := ⟨slot, 0⟩
private def passes : List Move := [.act .one .pass, .act .two .pass]
private def card (face : Face Text) (place : Place) : Card Text :=
  {printed := face, owner := .one, place}
private def field (face : Face Text) := card face (.battlefield .one)
private def artifact (abilities : List (Ability Text)) : Face Text :=
  {name := "Observer", types := [.artifact], abilities}
private def spell (op : Instruction []) : Card Text :=
  card {name := "Move objects", types := [.instant], abilities := [.text (.spell {instructions := [op]})]} (.stack .one)
private def fromAnywhere (zone : ZoneKind) (test : ObjectFilter := .isCard)
    (grouping : OccurrenceGrouping := .each) : Trigger :=
  .arrivesFromAnywhere {destination := zone, object := .matching test, grouping}
private def triggeredEvents (s : State Text) : List GameEvent :=
  s.waiting.filterMap fun a => match a.origin with | .trigger _ event _ => some event | _ => none

set_option maxRecDepth 6500 in
/-- CR 603.6c. An animated land that dies is a creature on the old board.
A card that lost creature type before departing recovers it in the graveyard.
The two observers therefore trigger for different members of one event. -/
theorem departure_and_arrival_use_different_characteristics : (do
    let witness := field (artifact [.text (.triggered (.dies (.hasType .creature)) {}),
      .text (.triggered (fromAnywhere .graveyard (.hasType .creature)) {})])
    let land := field {forest with stats := some ⟨2, 2⟩}
    let animate : Effect Text := {
      layer := .typeLine, timestamp := 1, selector := .ref (r 1), change := .typeLine [.addTypes [.creature]]}
    let changeType : Effect Text := {
      layer := .typeLine, timestamp := 2, selector := .ref (r 2)
      change := .typeLine [.removeTypes [.creature], .addTypes [.artifact]]}
    let op := Instruction.moveGroups [(.permanents (.refs [r 1, r 2]), .ownersGraveyard)]
    let before : State Text := {cards := [witness, land, field grizzlyBears, spell op], effects := [animate, changeType]}
    let pending ← replay book before passes
    let after ← play? book pending (.orderGraveyard .one [r 1, r 2])
    return triggeredEvents after == [
      .died (r 1), .changedZones [⟨r 2, .battlefield, .graveyard .one, .one⟩]] &&
      after.creatureDeathsThisTurn == 1) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 400.7e, 603.6c. A graveyard ability on a newcomer sees the whole
group. A departed battlefield observer only produces its look-back trigger.
The group's first arrivals remain independent when one card moves again. -/
theorem arriving_observer_sees_simultaneous_group : (do
    let old := field (artifact [.text (.triggered (.leavesBattlefield (.ref (r 1)) (some .graveyard)) {}),
      .text (.triggered (fromAnywhere .graveyard) {})])
    let qualifying := ObjectFilter.either (.hasType .artifact) (.hasType .creature)
    let newcomer := field {grizzlyBears with abilities := [.text (.scoped (.only [.graveyard])
      (.triggered (fromAnywhere .graveyard qualifying .oneOrMore) {instructions := [.returnToHand .eventArrivals]}))]}
    let op := Instruction.moveGroups [(.permanents (.refs [r 0, r 1]), .ownersGraveyard)]
    let pending ← replay book {cards := [old, newcomer, spell op]} passes
    let after ← play? book pending (.orderGraveyard .one [r 0, r 1])
    let [departure, arrival] := after.waiting | none
    let .trigger _ event _ := arrival.origin | none
    guard (departure.source == r 0 && arrival.source == (r 1).next &&
      event.publicArrivals == [(r 0).next, (r 1).next])
    let changed := (after.moveToTop (r 0).next .exile)
    let stack ← play? book changed (.stackTriggers .one (changed.waiting.map fun a => .plain a.id []))
    let done ← replay book stack (List.flatten (List.replicate changed.waiting.length passes))
    return (done.board.lookup (r 1).next.next).any (·.zone == .hand .one) &&
      (done.board.lookup (r 0).next.next).any (·.zone == .exile)) = some true := by decide +kernel

private def hiddenArrivalPosition : Option (State Text) := do
  let whenReturned := fromAnywhere .hand .isCard .oneOrMore
  let old := field (artifact [.text (.triggered whenReturned {})])
  let hidden := card (artifact [.text (.scoped (.only [.hand]) (.triggered whenReturned {}))]) .hand
  let op := Instruction.returnToHand (.permanents (.refs [r 0, r 1]))
  replay book {cards := [old, field grizzlyBears, hidden, spell op]} passes

set_option maxRecDepth 6500 in
/-- CR 603.2f, 603.10a. A publicly visible object moved to a hand uses the
look-back board. An unrelated unrevealed card in hand cannot observe it.
A trigger also cannot follow either item into the hidden destination. -/
theorem visible_objects_going_to_hand_look_back : (do
    let after ← hiddenArrivalPosition
    let [trigger] := after.waiting | none
    let .trigger _ event _ := trigger.origin | none
    return trigger.source == r 0 && event == .changedZones [
      ⟨r 0, .battlefield, .hand .one, .one⟩, ⟨r 1, .battlefield, .hand .one, .one⟩] &&
      event.publicArrivals.isEmpty && (trigger.lastKnown.lookup (r 1)).isSome) = some true := by decide +kernel

#guard (do
  let triggered ← hiddenArrivalPosition
  return (XMage.roundTripState triggered).toOption == some triggered) == some true

set_option maxRecDepth 6500 in
/-- CR 603.2c. Two milled cards produce a single grouped arrival, followed
by a distinct event when the resolving spell itself goes to the graveyard. -/
theorem milling_and_spell_disposal_are_separate_events : (do
    let watcher := field (artifact [.text (.triggered (fromAnywhere .graveyard .isCard .oneOrMore) {})])
    let before : State Text := {cards := [
      watcher, card forest .library, {card forest .library with position := 1},
      spell (.millCards .controller 2)]}
    let prompt ← replay book before passes
    let after ← play? book prompt (.orderGraveyard .one [r 2, r 1])
    return triggeredEvents after == [.changedZones [
      ⟨r 1, .library .one, .graveyard .one, .one⟩, ⟨r 2, .library .one, .graveyard .one, .one⟩],
      .changedZones [⟨r 3, .stack, .graveyard .one, .one⟩]]) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- A state-based death and a countered spell both publish their actual
graveyard arrivals, including a self-trigger from the new incarnation. -/
theorem state_based_and_countered_arrivals : (do
    let self := Trigger.arrivesFromAnywhere {destination := .graveyard, object := .thisObject}
    let dying := {field {grizzlyBears with abilities := [
      .text (.scoped (.only [.graveyard]) (.triggered self {}))]} with damage := 2}
    let afterDeath ← play? book {cards := [dying]} (.stateBased [])
    guard (triggeredEvents afterDeath == [.changedZones [⟨r 0, .battlefield, .graveyard .one, .one⟩]] &&
      afterDeath.waiting.map (·.source) == [(r 0).next])
    let watcher := field (artifact [.text (.triggered (fromAnywhere .graveyard) {})])
    let beforeCounter : State Text := {cards := [watcher, spell .nothing]}
    let countered ← counterSpell? beforeCounter (r 1) book
    return triggeredEvents countered == [.changedZones [⟨r 1, .stack, .graveyard .one, .one⟩]]) =
    some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 601.2i. The stack observer tests its clause after the additional
cost has removed the permanent. It sees a single successful placement. -/
theorem stack_arrival_is_checked_after_payment : (do
    let clause : RuleCondition [] := .matches (.specific (r 2).next) (.inZone (.graveyard .one))
    let watcher := field (artifact [.text (.triggered (fromAnywhere .stack) {} (some clause))])
    let bargain : Face Text := {
      name := "Bargain", types := [.instant], cost := some {}
      abilities := [.text (.castAddition (.bargain 0)), .text (.spell {})]}
    let offer := card bargain .hand
    let before : State Text := {cards := [watcher, offer, field alphaMyr]}
    let move ← Play.prepareCast? book before .one (r 1) [] (choices := {
      spellAdditions := [⟨.bargain 0, []⟩], zonePayments := [(0, r 2)]})
    let after ← play? book before move
    return triggeredEvents after == [.changedZones [⟨r 1, .hand .one, .stack, .one⟩]] &&
      (after.board.lookup (r 2).next).any (·.zone == .graveyard .one)) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 603.6a–b. A land enters as a creature immediately under a static
effect. It triggers its own ability and those of existing permanents. -/
theorem entering_land_has_continuous_types : (do
    let animation : ContinuousRule := {
      selector := .hasType .land, change := .typeLine [.addTypes [.creature]], additional := [.setStats ⟨2, 2⟩]}
    let source := field {name := "Land animation", types := [.enchantment], abilities := [.continuous animation]}
    let observer := field (artifact [.text (.triggered (.enters (.hasType .creature)) {}),
      .text (.triggered (fromAnywhere .battlefield (.hasType .creature)) {})])
    let land := card {forest with abilities := [.text (.triggered .selfEnters {})]} .hand
    let before : State Text := {cards := [source, observer, land]}
    guard ((before.board.lookup (r 2)).any (fun o => !o.values.face.types.contains .creature))
    let after ← play? book before (.act .one (.playLand (r 2)))
    let newcomer ← after.board.lookup (r 2).next
    return newcomer.values.face.types.contains .creature &&
      after.waiting.map (·.source) == [r 1, r 1, (r 2).next] &&
      triggeredEvents after == [.changedZones [⟨r 2, .hand .one, .battlefield, .one⟩],
        .enteredBattlefield (r 2).next, .enteredBattlefield (r 2).next]) = some true := by decide +kernel

end Qedh.Tests.ZoneArrivals
