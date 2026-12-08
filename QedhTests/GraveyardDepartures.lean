import QedhTests.XMage.Snapshot

namespace Qedh.Tests.GraveyardDepartures
open Cards

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot,generation⟩
private def card (face : Face Text) (place : Place) (owner := Player.one) : Card Text := {printed := face, owner, place}
private def passes := [Move.act .one .pass, .act .two .pass]
private def group : GraveyardDepartureTrigger :=
  {owner := .controller, card := .hasType .creature, grouping := .oneOrMore}
private def listen (event : Trigger) : Ability Text :=
  .text (.triggered event {instructions := [.adjustLife .controller .gain .eventAmount]})
private def batch : Option (State Text) := do
  let observer := {grizzlyBears with abilities := [
    .text (.scoped (.only [.graveyard]) (.triggered (.leavesGraveyard group)
      {instructions := [.adjustLife .controller .gain .eventAmount, .exileObjects .eventArrivals]})),
    .text (.scoped (.only [.graveyard]) (.triggered (.otherObject (.leavesGraveyard group)) {}))]}
  let perCard := {forest with abilities := [listen (.leavesGraveyard {group with grouping := .each})]}
  let spell : Face Text := {name := "Exile", types := [.instant], abilities :=
    [.text (.spell {instructions := [.exileObjects (.cardsIn .graveyard .controller)]})]}
  let response : Face Text := {name := "Exile again", types := [.instant], cost := some {}, abilities :=
    [.text (.spell {instructions := [.exileObjects (.one (.specific (r 1 1)))]})]}
  let s : State Text := {cards := [card spell (.stack .one), card observer .graveyard, card grizzlyBears .graveyard,
    card forest .graveyard, card grizzlyBears .graveyard .two, card perCard (.battlefield .one), card response .hand]}
  replay book s passes

/-- CR 603.2c, 603.10a. The graveyard observer sees its own departure. A
second ability excludes itself before grouping. A battlefield observer sees
two individual creatures. All three abilities use the same pre-move board. -/
theorem simultaneous_graveyard_departures : (do
    let s ← batch
    let [together,other,eachA,eachB] := s.waiting | none
    let cards := fun (a : AbilityInstance Text) => match a.origin with
      | .trigger _ (.cardsLeftGraveyards xs) _ => xs.map GraveyardDeparture.card
      | _ => []
    guard (together.source == r 1 && together.controller == .one && cards together == [r 1,r 2] &&
      cards other == [r 2] && cards eachA == [r 1] && cards eachB == [r 2] &&
      (together.lastKnown.lookup (r 1)).isSome)
    guard ((together.lastKnown.lookup (r 2)).any (·.zone == .graveyard .one) &&
      other.origin.publicArrival? == some (r 2 1) && (s.board.lookup (r 4)).any (·.zone == .graveyard .two))
    let stack ← play? book s (.stackTriggers .one (s.waiting.map fun a => .plain a.id))
    let done ← replay book stack (List.replicate 4 passes).flatten
    return done.life.one == 24 && done.stack.isEmpty && done.waiting.isEmpty) = some true := by decide +kernel

#guard (do
    let s ← batch
    let loaded ← (XMage.roundTripState s).toOption
    return loaded == s) == some true

/-- CR 400.7e/8. While the group trigger waits, a response exiles the
first card again. The trigger can still act on the second card only. -/
theorem group_follows_individual_incarnations : (do
    let s ← batch
    let stacked ← play? book s (.stackTriggers .one (s.waiting.map fun a => .plain a.id))
    let response ← play? book stacked (.act .one (.cast (r 6) []))
    let after ← replay book response passes
    guard ((after.board.lookup (r 1 2)).isSome && (after.board.lookup (r 2 1)).isSome)
    let done ← replay book after (List.replicate 4 passes).flatten
    return (done.board.lookup (r 1 2)).any (·.zone == .exile) &&
      (done.board.lookup (r 2 2)).any (·.zone == .exile)) = some true := by decide +kernel

/-- CR 603.10a/c, 701.3d. Returning an enchanted card from a graveyard
detaches its Aura. The graveyard-only trigger and the old link are observed
before the creature enters. Its battlefield-only departure trigger cannot fire. -/
theorem entry_uses_old_zone_and_attachment : (do
    let ability := AbilityText.triggered (.leavesGraveyard {}) {}
    let returning := {grizzlyBears with abilities := [.text (.scoped (.only [.graveyard]) ability), .text ability]}
    let aura : Face Text := {
      name := "Aura", types := [.enchantment], subtypes := [.classified .enchantment "Aura"]
      abilities := [.enchant (.object (.inZone (.graveyard .one))), listen (.attachmentChanged .unattached)]}
    let spell : Face Text := {name := "Return", types := [.instant], abilities :=
      [.text (.spell {instructions := [.putOnBattlefield (.specific (r 1)) .controller]})]}
    let s : State Text := {cards := [card spell (.stack .one), card returning .graveyard,
      {card aura (.battlefield .one) with attachment := some ⟨.object (r 1),false⟩}]}
    let done ← replay book s passes
    let [detach,leave] := done.waiting | none
    let .trigger _ (.attachmentChanged .unattached gear host) _ := detach.origin | none
    return gear == r 2 && host == .object (r 1) && detach.origin.subject? == some gear &&
      leave.source == r 1 && leave.index == 0 && leave.origin.publicArrival? == some (r 1 1) &&
      (done.board.lookup (r 1 1)).any (·.zone == .battlefield) &&
      (done.board.lookup (r 2)).any (·.card.attachment.isNone)) = some true := by decide +kernel

/-- CR 601.2a, 603.10a. Only a committed cast takes the card out of the
graveyard. Ordinary passes and invalid attempts cannot produce a second event. -/
theorem casting_observes_departure : (do
    let permission : CastPermission := {condition := .inZone .spell (.ofActor .graveyard), timing := .withPriority}
    let observer := {forest with abilities := [.text (.staticRules {castPermissions := [permission]}),
      listen (.leavesGraveyard {destination := some .stack})]}
    let spell : Face Text := {name := "Instant", types := [.instant], cost := some {}}
    let s : State Text := {cards := [card observer (.battlefield .one), card spell .graveyard]}
    let route := CastMethod.granted (r 0) 0 0 .printed .asProduced
    guard ((play? book s (.act .one (.cast (r 1) [.player .two] route))).isNone)
    let cast ← Play.prepareCast? book s .one (r 1) [] route
    let after ← play? book s cast
    let [a] := after.waiting | none
    let .trigger _ (.cardsLeftGraveyards [receipt]) _ := a.origin | none
    return receipt == ⟨r 1,.one,.stack⟩ && (after.board.lookup (r 1 1)).any (·.zone == .stack) &&
      (play? book after (.act .one .pass)).isNone) = some true := by decide +kernel

end Qedh.Tests.GraveyardDepartures
