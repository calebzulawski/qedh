import Qedh.Play
import Qedh.Cards

namespace Qedh.Tests.TapTriggers
open Cards

private def ref (slot : Nat) : Ref := ⟨slot, 0⟩
private def card (face : Face Text) (place : Place := .battlefield .one) : Card Text :=
  {printed := face, owner := .one, place, controlledSinceTurnBegan := some .one}

private def watcher (trigger : Trigger) : Face Text :=
  {name := "Tap observer", types := [.artifact], abilities := [.text (.triggered trigger {})]}

private def spell (body : AbilityBody) : Face Text :=
  {name := "Tap effect", types := [.instant], abilities := [.text (.spell body)]}

private def events (s : State Text) := s.waiting.filterMap fun a => match a.origin with
  | .trigger _ occurrence _ => some occurrence
  | _ => none

private def passes := [Move.act .one .pass, .act .two .pass]

/-- CR 603.2e, 701.26a. Both first taps see the second creature tapped.
The creature already tapped and the repeated instruction contribute no events. -/
theorem tap_batch : (do
    let matching := ObjectFilter.both (.hasType .creature)
      (.existsOnBoard (.both (.ref (ref 1)) .tapped))
    let tap : Instruction [] := .tapObjects (.permanents (.hasType .creature))
    let s : State Text := {
      cards := [card grizzlyBears, card grizzlyBears, {card grizzlyBears with tapped := true},
        card (watcher (.taps (.matching matching .everyone))),
        card (spell {instructions := [.sequence tap tap]}) (.stack .one)]}
    let done ← replay book s passes
    return events done == [.tapped (ref 0), .tapped (ref 1)] &&
      done.priorityCheckpoint? book == some (.stackTriggers .one)) = some true := by decide +kernel

/-- CR 603.2e. Entering tapped starts a new permanent in that status. An
untap followed by a tap produces both of the corresponding events. -/
theorem enters_tapped : (do
    let watch := watcher (.either (.taps .any) (.untaps .any))
    let body := AbilityBody.withTarget (.object (.inZone (.graveyard .one))) fun target =>
      [.putOnBattlefield (.object target) .controller (tapped := true)]
    let s : State Text := {
      cards := [card watch, card grizzlyBears .graveyard,
        card (spell body) (.stack .one [.object (ref 1)])]}
    let entered ← replay book s passes
    let arrival := (ref 1).next
    guard (entered.waiting.isEmpty && entered.tapStatus? arrival == some true)
    let untapped := untapObjects book entered [arrival]
    return events (untapped.tapObjects [arrival, arrival] book) == [.untapped arrival, .tapped arrival]) =
    some true := by decide +kernel

/-- CR 508.1f–m. The ordinary attacker taps before the payment. The
vigilant attacker joins combat without tapping, and the land pays the charge. -/
theorem attack_tap_before_payment : (do
    let tax : Ability Text := .combatCost {scope := .attack .thisObject, price.mana.generic := 1}
    let attacker := {grizzlyBears with abilities := [tax]}
    let vigilant := {grizzlyBears with abilities := [.keyword .vigilance]}
    let attackers := [ref 0, ref 1]
    let attack := attackers.map fun r => Attack.mk r (.player .two)
    let observer := watcher (.either (.taps .any) (.attacks {grouping := .together}))
    let s : State Text := {
      step := .attackers, window := .turnAction
      cards := [card attacker, card vigilant, card forest, card observer]}
    guard ((play? book s (.act .one (.attack attackers))).isNone)
    let move ← Play.prepareCombat? book s .one (.attackers attack)
    let declared ← play? book s move
    return declared.attackers == attackers && declared.tapStatus? (ref 1) == some false &&
      events declared == [.tapped (ref 0), .tapped (ref 2),
        .attackersDeclared .one attack]) = some true := by decide +kernel

/-- A tap-symbol payment queues the source's trigger before a later
sacrifice cost removes the source. Its old characteristics remain readable. -/
theorem tap_then_sacrifice : (do
    let face : Face Text := {
      name := "Paid source", types := [.artifact], cost := some {generic := 3}
      abilities := [
        .text (.activated {tapSource := true, zoneCosts := [.source .sacrifice]} {}),
        .text (.triggered .taps {instructions :=
          [.adjustLife (.one .controller) .gain (.objectQuantity .eventSubject .manaValue)]})]}
    let s : State Text := {cards := [card face]}
    let paid ← play? book s (.act .one (.activate (ref 0) 0 []))
    let [waiting] := paid.waiting | none
    guard (events paid == [.tapped (ref 0)] && (paid.board.lookup (ref 0)).isNone &&
      (waiting.lastKnown.lookup (ref 0)).isSome)
    let resolved ← replay book paid (.stackTriggers .one [.plain waiting.id] :: passes)
    return resolved.life.one == 23 && resolved.stack.map StackObject.id == [.ability 0]) =
    some true := by decide +kernel

/-- A duration that lasts while the source is untapped can end at the
tap itself. The ability restored by that expiration sees the tap. -/
theorem tap_expires_suppression : (do
    let duration := Duration.asLongAs (.source (.neg .tapped))
    let suppress := AbilityBody.withTarget (.object (.inZone .battlefield)) fun target =>
      [.continuousEffect (.target target) .removeAbilities [] duration]
    let source := {forest with abilities := [.text (.activated {} suppress)]}
    let s : State Text := {cards := [card source, card (watcher (.taps .any))]}
    let suppressed ← replay book s (.act .one (.activate (ref 0) 0 [.object (ref 1)]) :: passes)
    let observer ← suppressed.board.lookup (ref 1)
    guard (observer.values.face.abilities.isEmpty && suppressed.effects.length == 1)
    let tapped ← play? book suppressed (.act .one (.tapForMana (ref 0) (.colored .green)))
    return tapped.effects.isEmpty && events tapped == [.tapped (ref 0)]) = some true := by decide +kernel

/-- CR 106.12a, 603.2e. The cost and mana production see different pools.
A trigger that observes either event receives an occurrence for each. -/
theorem mana_tap_and_production : (do
    let green := Mana.colored .green
    let hasMana := RuleCondition.atLeast (.manaInPool .controller green) (.constant 1)
    let produces := Trigger.tappedForManaOf .controller .any [green]
    let either := Trigger.either .taps (.tappedForMana .controller .any)
    let see : Ability Text := .text (.triggered either {instructions := [.addMana .controller [green]]})
    let waitForTap : Ability Text := .text (.triggered .taps {} (some (.neg hasMana)))
    let waitForProduction : Ability Text := .text (.triggered produces {} (some hasMana))
    let other := Trigger.tappedForManaOf .controller .any [.colored .red]
    let bonus := fun trigger => Ability.text (α := Text)
      (.triggered trigger {instructions := [.addMana .controller [green]]})
    let s : State Text := {cards := [card {forest with abilities :=
      [see, waitForTap, waitForProduction, bonus produces, bonus other]}]}
    let tapped ← play? book s (.act .one (.tapForMana (ref 0) green))
    let first := GameEvent.tapped (ref 0)
    let second := GameEvent.tappedForMana .one (ref 0) green
    guard (events tapped == [first, first, second, second] &&
      tapped.waiting.map AbilityInstance.index == [0, 1, 0, 2] &&
      tapped.mana.one == [green, green] && tapped.stack.isEmpty)
    let done ← replay book tapped (.stackTriggers .one [.plain 0, .plain 1, .plain 3, .plain 2] :: passes)
    return done.mana.one == [green, green, green]) = some true := by decide +kernel

end Qedh.Tests.TapTriggers
