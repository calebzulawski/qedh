import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Resolution
open Cards

private def card (face : Face Text) (place : Place) (owner := Player.one) : Card Text :=
  {printed := face, owner, place}

private def artifact (abilities : List (Ability Text)) : Face Text :=
  {name := "Observer", types := [.artifact], abilities}

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot, generation⟩
private def passes := [Move.act .one .pass, .act .two .pass]

private def resolutions (s : State Text) : List ResolutionEvent :=
  s.waiting.filterMap fun a => match a.origin with
    | .trigger _ (.resolved event) _ => some event
    | _ => none

theorem pending_choice_defers_completion [DecidableEq α] (rules : Rulebook α) (s : State α)
    (item : StackObject α) (success : Bool) (prompt : ResolutionPrompt α)
    (playing : s.outcome = none) (pending : s.resolutionPrompt = some prompt) :
    finishResolution rules s item success = s.combineLibraryFinds := by
  simp [finishResolution, playing, pending]

/-- CR 608.2m/p, 608.2h. The spell changes color and leaves the stack. Its
remaining payment lowers the caster's life before the final event. -/
private def departedPrompt : Option (State Text) := do
  let condition := Trigger.resolves (.both (.controlledBy .opponents) (.spell (.hasColor .blue))) (some (.spell (r 0)))
  let observer := artifact [.text (.triggered condition
    {instructions := [.givePlayerCounters (.one .triggeringPlayer) .energy 1]}
    (some (.neg (.atLeast (.lifeTotal .triggeringPlayer) (.constant 20)))))]
  let face : Face Text := {name := "Spell", types := [.instant], abilities := [.text (.spell {instructions := [
    .untilEndOfTurn .source (.setColors [.blue]), .withResult (.exile .source) .nothing,
    .ifPaysCost .controller .optional (.resources {life := 1}) .nothing .nothing]})]}
  replay book {cards := [card face (.stack .one) .two, card observer (.battlefield .two) .two]} passes

theorem completion_after_last_instruction : (do
    let paused ← departedPrompt
    let old ← paused.resolutionDepartures.lookup (r 0)
    guard (paused.stack.isEmpty && paused.waiting.isEmpty && old.values.face.colors == [.blue])
    let no_ ← play? book paused (.answerCost .one none)
    guard (no_.waiting.isEmpty && no_.resolutionDepartures.isEmpty)
    let paid ← play? book paused (.answerCost .one (some {}))
    let watcher ← paid.waiting.head?
    let remembered ← watcher.lastKnown.lookup (r 0)
    guard (resolutions paid == [⟨.spell (r 0), .one, []⟩] && watcher.controller == .two &&
      remembered == old && paid.resolutionDepartures.isEmpty && paid.priorityHolder?.isNone)
    let done ← replay book paid (.stackTriggers .two [.plain watcher.id []] :: passes)
    return done.playerCounters.one == [.energy] && done.waiting.isEmpty && done.stack.isEmpty) =
    some true := by decide +kernel

#guard (do
  let paused ← departedPrompt
  let loaded ← (XMage.roundTripState paused).toOption
  let finished ← play? book loaded (.answerCost .one (some {}))
  let saved ← (XMage.roundTripState finished).toOption
  return loaded == paused && saved == finished && resolutions saved == [⟨.spell (r 0), .one, []⟩]) == some true

/-- CR 608.3a/p (completion after permanent entry). The new permanent can
observe its own spell finishing. Its as-entry choice precedes that observation. -/
theorem entry_before_completion : (do
    let face := artifact [
      .chooseEntryForm {stats := ⟨1,1⟩} {stats := ⟨2,2⟩},
      .text (.triggered (.resolves .permanentSpell (some (.spell (r 0)))) {})]
    let paused ← replay book {cards := [card face (.stack .one)]} passes
    guard (paused.waiting.isEmpty && paused.resolutionPrompt.isSome)
    let entered ← play? book paused (.chooseEntryForm .one 1)
    let watcher ← entered.waiting.head?
    return resolutions entered == [⟨.spell (r 0), .one, []⟩] && watcher.source == r 0 1 &&
      (entered.board.lookup watcher.source).any (·.zone == .battlefield) && entered.stack.isEmpty) =
    some true := by decide +kernel

/-- An illegal target, an intervening condition that has become false and
countering a stack object all suppress completion. -/
theorem unsuccessful_objects_do_not_trigger : (do
    let observer := artifact [.text (.triggered (.resolves .any) {})]
    let spell : Face Text := {name := "Targeted spell", types := [.instant], abilities := [
      .text (.spell (AbilityBody.withTarget creatureSlot fun _ => []))]}
    let s : State Text := {cards := [card spell (.stack .one [.object (r 7)]), card observer (.battlefield .one)]}
    let failed ← replay book s passes
    let noSpell := counterStackObject book s (.spell (r 0))
    let condition : RuleCondition [] := .atLeast (.lifeTotal .controller) (.constant 21)
    let triggered : AbilityInstance Text := {
      id := 4, source := r 1, index := 0, key := none, controller := .one
      origin := .trigger .selfEnters (.enteredBattlefield (r 1)) (some condition), program := .fixed {}}
    let stopped ← replay book (noSpell.pushAbility triggered []) passes
    return failed.waiting.isEmpty && failed.stack.isEmpty && noSpell.waiting.isEmpty &&
      stopped.waiting.isEmpty && stopped.stack.isEmpty) = some true := by decide +kernel

/-- CR 608.2m. At this checkpoint the ability has already started resolving.
Removing its stack entry leaves the captured continuation available. -/
theorem absent_ability_finishes : (do
    let body : AbilityBody := {instructions := [
      .ifPaysCost .controller .optional (.resources {life := 1}) .nothing .nothing,
      .givePlayerCounters .controller .ticket 1]}
    let face := artifact [.text (.activated {zoneCosts := [.source .sacrifice]} body)]
    let watcher := artifact [.text (.triggered (.resolves .activated (some (.ability 0))) {})]
    let s : State Text := {cards := [card face (.battlefield .one), card watcher (.battlefield .two) .two]}
    let paused ← replay book s (.act .one (.activate (r 0) 0 []) :: passes)
    guard (paused.resolutionPrompt.isSome && paused.waiting.isEmpty && (paused.board.lookup (r 0)).isNone)
    let absent := {paused with stackAbilities := []}
    let done ← play? book absent (.answerCost .one none)
    return done.playerCounters.one == [.ticket] && done.stack.isEmpty &&
      resolutions done == [⟨.activated 0 (r 0) 0 0, .one, []⟩]) = some true := by decide +kernel

theorem mana_ability_finishes_without_a_stack_item : (do
    let which := StackFilter.both .activated (.controlledBy .opponents)
    let watcher := artifact [.text (.triggered (.resolves which) {}),
      .text (.triggered (.resolves which (some (.ability 0))) {})]
    let s : State Text := {cards := [card forest (.battlefield .one), card watcher (.battlefield .two) .two]}
    let paid ← play? book s (.act .one (.tapForMana (r 0) (.colored .green)))
    return paid.mana.one == [.colored .green] && paid.stack.isEmpty &&
      resolutions paid == [⟨.tapForMana (r 0) (.colored .green), .one, []⟩]) = some true := by decide +kernel

private def increase (rule : TriggerIncrease) : Face Text :=
  artifact [.text (.staticRules {additionalTriggers := [rule]})]

/-- CR 603.2d. Two increases of one and two create four independently
orderable occurrences. The controller may pay for just one of them. -/
theorem additive_triggers_make_independent_choices : (do
    let body : AbilityBody := {instructions := [.ifPaysCost .controller .optional (.resources {life := 1})
      (.givePlayerCounters .controller .ticket 1) .nothing]}
    let observer := artifact [.text (.triggered .selfEnters body)]
    let s : State Text := {cards := [card observer (.battlefield .one),
      card (increase {}) (.battlefield .one), card (increase {additional := 2}) (.battlefield .two) .two]}
    let captured := recordEvent book s (.enteredBattlefield (r 0))
    guard (captured.waiting.map AbilityInstance.id == [0,1,2,3] && captured.nextAbilityId == 4 &&
      captured.waiting.all (fun a => a.controller == .one && a.source == r 0 && a.program == .fixed body))
    let placed ← play? book captured (.stackTriggers .one ([2,0,3,1].map (fun id => .plain id [])))
    guard (placed.stack.length == 4)
    let answer := fun (pay : Option Payment) => passes ++ [.answerCost .one pay]
    let done ← replay book placed (answer none ++ answer (some {}) ++ answer none ++ answer none)
    return done.life.one == 19 && done.playerCounters.one == [.ticket] && done.stack.isEmpty &&
      done.waiting.isEmpty) = some true := by decide +kernel

/-- The same departure can satisfy a death modifier and a battlefield-exit
trigger. Both see the creature as it was before destruction. -/
theorem death_increases_a_departure_trigger :
    let s : State Text := {cards := [card (artifact [.text (.triggered
      (.leavesBattlefield (.hasType .creature)) {})]) (.battlefield .one),
      card (increase {cause := some (.dies (.hasType .creature))}) (.battlefield .one),
      card {name := "Creature", types := [.creature], stats := some ⟨1,1⟩} (.battlefield .two) .two]}
    let done := destroyPermanent book s (r 2)
    done.waiting.map AbilityInstance.id = [0,1] ∧ done.waiting.all (·.source == r 0) := by decide +kernel

end Qedh.Tests.Resolution
