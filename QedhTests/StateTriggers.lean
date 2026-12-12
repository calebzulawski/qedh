import Qedh.Play
import Qedh.Cards

namespace Qedh.Tests.StateTriggers
open Cards

private def card (face : Face Text) (place : Place) (owner := Player.one) : Card Text :=
  {printed := face, place, owner}

private def instant (body : AbilityBody) : Face Text :=
  {name := "Instant", types := [.instant], cost := some {}, abilities := [.text (.spell body)]}

private def watch (condition : RuleCondition []) (body : AbilityBody := {}) : Face Text :=
  {name := "Observer", types := [.artifact], abilities := [.text (.triggered (.state condition) body)]}

private def passes := [Move.act .one .pass, .act .two .pass]

/-- A cast empties the hand. The trigger goes above the spell and does
not trigger again while its first instance is waiting or on the stack. -/
theorem last_card_cast : (do
    let watcher := watch (.neg (.atLeast (.handSize .controller) (.constant 1)))
      {instructions := [.drawCards .controller 1]}
    let start : State Text := {cards :=
      [card watcher (.battlefield .one), card (instant {}) .hand, card forest .library]}
    let cast ← play? book start (.act .one (.cast ⟨1, 0⟩ []))
    guard (cast.waiting.map AbilityInstance.id == [0] &&
      cast.priorityCheckpoint? book == some (.stackTriggers .one))
    let stacked ← play? book cast (.stackTriggers .one [.plain 0])
    guard (stacked.waiting.isEmpty && stacked.stack.map StackObject.id == [.ability 0, .spell ⟨1, 1⟩])
    let passed ← play? book stacked (.act .one .pass)
    guard (passed.waiting.isEmpty)
    let final ← play? book passed (.act .two .pass)
    return final.waiting.isEmpty && (final.board.handCards .one).length == 1 &&
      final.stack.map StackObject.id == [.spell ⟨1, 1⟩]) = some true := by decide +kernel

/-- A condition can hold after mana is spent and become false when life
is paid. The accepted activation keeps the occurrence for the checkpoint. -/
theorem state_during_payment : (do
    let green := Mana.colored .green
    let condition := RuleCondition.both
      (.neg (.atLeast (.manaInPool .controller green) (.constant 1)))
      (.atLeast (.lifeTotal .controller) (.constant 20))
    let watcher := watch condition
    let source : Face Text := {
      name := "Source", types := [.artifact]
      abilities := [.text (.activated {mana := {generic := 1}, life := 1} {})]}
    let start : State Text := {
      mana := ⟨[green], []⟩
      cards := [card watcher (.battlefield .one), card source (.battlefield .one)]}
    guard ((play? book start (.act .one (.activate ⟨1, 0⟩ 0 []))).isNone)
    let paid ← play? book start (.act .one (.activate ⟨1, 0⟩ 0 []) {spent := [green]})
    return paid.life.one == 19 && paid.waiting.map AbilityInstance.id == [1] &&
      paid.priorityCheckpoint? book == some (.stackTriggers .one)) = some true := by decide +kernel

/-- Countering or resolving an original allows the state to trigger again.
A copy can still be on the stack when the next occurrence triggers. -/
theorem counter_and_resolve_retrigger : (do
    let watcher := watch (.atLeast (.lifeTotal .controller) (.constant 21))
      {instructions := [.changeLife .controller 1]}
    let opener := instant {instructions := [.changeLife .controller 1]}
    let copier := instant (AbilityBody.withTarget (.stackObject .triggered) fun item =>
      [.copyStackObject item])
    let counter := instant (AbilityBody.withTarget (.stackObject .triggered) fun item =>
      [.counterStackObject item])
    let start : State Text := {cards := [card watcher (.battlefield .one),
      card opener (.stack .one), card copier .hand, card counter .hand]}
    let stacked ← replay book start (passes ++ [.stackTriggers .one [.plain 0]])
    let copied ← replay book stacked (.act .one (.cast ⟨2, 0⟩ [.ability 0]) :: passes)
    guard (copied.waiting.isEmpty && copied.stack.map StackObject.id == [.ability 1, .ability 0])
    let stopped ← replay book copied (.act .one (.cast ⟨3, 0⟩ [.ability 0]) :: passes)
    guard (stopped.waiting.map AbilityInstance.id == [2] && stopped.stack.map StackObject.id == [.ability 1])
    let final ← replay book stopped (.stackTriggers .one [.plain 2] :: passes)
    return final.life.one == 22 && final.waiting.map AbilityInstance.id == [3] &&
      final.stack.map StackObject.id == [.ability 1]) = some true := by decide +kernel

/-- The source that returns is a fresh object. Both incarnations' triggers
can wait on the stack, and the earlier one can read its original source. -/
theorem returning_source_triggers_independently : (do
    let condition := RuleCondition.atLeast (.lifeTotal .controller) (.constant 21)
    let ability : AbilityBody :=
      {instructions := [.adjustLife (.one .controller) .gain (.objectQuantity .source .manaValue)]}
    let watcher := {watch condition ability with cost := some {generic := 2}}
    let opener := instant {instructions := [.changeLife .controller 1]}
    let blink := instant (AbilityBody.withTarget (.object (.inZone .battlefield)) fun target =>
      [.bindObject (.exile (.object target)) fun exiled => .putOnBattlefield exiled .controller])
    let start : State Text := {cards := [card watcher (.battlefield .one),
      card opener (.stack .one), card blink .hand]}
    let stacked ← replay book start (passes ++ [.stackTriggers .one [.plain 0]])
    let returned ← replay book stacked (.act .one (.cast ⟨2, 0⟩ [.object ⟨0, 0⟩]) :: passes)
    let [previous] := returned.stackAbilities | none
    let [waiting] := returned.waiting | none
    return previous.ability.source == ⟨0, 0⟩ && (previous.ability.lastKnown.lookup ⟨0, 0⟩).isSome &&
      waiting.id == 1 && waiting.source == ⟨0, 2⟩) = some true := by decide +kernel

/-- Simultaneous state triggers enter the usual APNAP checkpoint. Equal
declarations on one source still represent independent abilities. -/
theorem simultaneous_occurrences : (do
    let condition := RuleCondition.atLeast (.lifeTotal (.specified .one)) (.constant 21)
    let watcher := watch condition
    let repeated := {watcher with abilities := watcher.abilities ++ watcher.abilities}
    let opener := instant {instructions := [.changeLife .controller 1]}
    let start : State Text := {cards := [card watcher (.battlefield .two) .two,
      card repeated (.battlefield .one), card opener (.stack .one)]}
    let fired ← replay book start passes
    guard (fired.priorityCheckpoint? book == some (.stackTriggers .one) &&
      fired.waiting.map AbilityInstance.id == [0, 1, 2] &&
      (play? book fired (.stackTriggers .two [.plain 0])).isNone)
    let active ← play? book fired (.stackTriggers .one [.plain 2, .plain 1])
    let final ← play? book active (.stackTriggers .two [.plain 0])
    return final.waiting.isEmpty && final.stack.map StackObject.id == [.ability 0, .ability 1, .ability 2]) =
    some true := by decide +kernel

/-- Expiring a temporary effect during cleanup can make a state trigger
wait and force the exceptional priority checkpoint in that cleanup. -/
theorem cleanup_observes_state : (do
    let condition := RuleCondition.atLeast (.powerOf .source) (.constant 2)
    let creature := {watch condition with types := [.creature], stats := some ⟨2, 2⟩}
    let start : State Text := {
      step := .endStep, cards := [card creature (.battlefield .one)]
      effects := [{
        layer := .ptModify, timestamp := 1, selector := .ref ⟨0, 0⟩
        duration := .untilEndOfTurn, change := .addStats ⟨-1, 0⟩}] }
    let cleanup ← replay book start passes
    return cleanup.step == .cleanup && cleanup.turn == start.turn &&
      cleanup.waiting.map AbilityInstance.id == [0] &&
      cleanup.priorityCheckpoint? book == some (.stackTriggers .one)) = some true := by decide +kernel

end Qedh.Tests.StateTriggers
