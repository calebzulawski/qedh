import QedhTests.XMage.Snapshot

namespace Qedh.Tests.EarlyEnd
open Cards

private def passes : List Move := [.act .one .pass, .act .two .pass]

private def position (ops : List (Instruction [])) (watch : List (Ability Text) := []) : State Text :=
  let spell : Face Text := {name := "Spell", types := [.instant], abilities := [.text (.spell {instructions := ops})]}
  {cards := [{printed := spell, owner := .one, place := .stack .one},
             {printed := grizzlyBears, owner := .two, place := .stack .two, position := 1},
             {printed := {grizzlyBears with abilities := watch}, owner := .one, place := .battlefield .one}]}

private def watches (event : Trigger) : Ability Text := .text (.triggered event {})

/-- The first life gain triggers before the process. Only the later gain reaches
cleanup. The skipped end step does not trigger, and priority requires a second cleanup. -/
theorem ending_turn_triggers : (do
    let s := position [.changeLife .controller 1, .endEarly .turn, .changeLife .controller 1]
      [watches (.gainsLife .controller), watches (.begins .everyone (.step .endStep))]
    let exiled ← replay book s passes
    guard (exiled.window == .ending .turn && exiled.stack.isEmpty && exiled.life.one == 22)
    guard ((exiled.board.inZone .exile).length == 2 && exiled.waiting.map (·.id) == [1])
    guard (exiled.priorityHolder?.isNone && (play? book exiled (.stackTriggers .one [.plain 1])).isNone)
    let cleaned ← play? book exiled .finishEnding
    guard (cleaned.step == .cleanup && cleaned.waiting.map (·.id) == [1])
    let responds ← play? book cleaned (.stackTriggers .one [.plain 1])
    guard (responds.priorityHolder? book == some .one)
    let done ← replay book responds (passes ++ passes)
    return done.turn == 2 && done.step == .untap) = some true := by decide +kernel

/-- An ability and a spell copy retain their identities in exile until the check.
The check also sees lethal damage before cleanup would clear it. -/
theorem ending_checks_exiled_objects (part : EarlyEnd) : (do
    let s := position [.continuousEffect (.controlled (.hasType .creature)) (.stats ⟨0,-1⟩) [] .untilEndOfTurn,
      .endEarly part]
    let a : AbilityInstance Text := {
      id := 9, source := ⟨2,0⟩, index := 0, key := none,
      controller := .one, origin := .activation {}, program := .fixed {}}
    let s := {s with
      step := .beginCombat, stackAbilities := [⟨a,[],2,[]⟩],
      cards := (s.cards.modify 1 fun c => {c with kind := .spellCopy})}
    let s := s.edit ⟨2,0⟩ fun c => {c with damage := 1}
    let exiled ← replay book s passes
    guard (exiled.exiledAbilities.map (·.ability.id) == [9] && (play? book exiled .finishEnding).isNone)
    let checked ← play? book exiled (.stateBased [])
    guard (checked.exiledAbilities.isEmpty && checked.cards[1]?.any (·.ceased) &&
      checked.cards[2]?.any (·.place == .graveyard))
    let done ← play? book checked .finishEnding
    return done.step == (if part == .turn then .untap else .postcombatMain) &&
      done.cards[0]?.any (·.place == .exile)) = some true := by
  cases part <;> decide +kernel

/-- Both procedures use the same boundary between old and newly triggered abilities.
The spell's remaining text can suspend after exile, and its controller still answers. -/
private def triggerBoundary (part : EarlyEnd) : Option (State Text) := do
  let s := position [.changeLife .controller 1, .endEarly part,
    .ifPaysCost .controller .optional (.resources {life := 1}) .nothing .nothing,
    .changeLife .controller 1] [watches (.gainsLife .controller)]
  let paused ← replay book {s with step := .beginCombat} passes
  guard (paused.stack.isEmpty && paused.endingAfterResolution == some part &&
    paused.waiting.isEmpty && paused.resolutionPrompt.isSome)
  let ready ← play? book paused (.answerCost .one none)
  guard (ready.window == .ending part && ready.waiting.map (·.id) == [1])
  let entered ← play? book ready .finishEnding
  guard (entered.step == (if part == .turn then .cleanup else .postcombatMain) &&
    entered.priorityHolder?.isNone)
  play? book entered (.stackTriggers .one [.plain 1])

theorem triggers_wait_for_destination (part : EarlyEnd) :
    (triggerBoundary part).any (fun s => s.stack.length == 1 && s.priorityHolder? book == some .one) = true := by
  cases part <;> decide +kernel

#guard (do
  let s := position [.endEarly .turn, .ifPaysCost .controller .optional (.resources {life := 1}) .nothing .nothing]
  let paused ← replay book s passes
  let saved ← (XMage.roundTripState paused).toOption
  guard (saved == paused)
  let ready ← play? book saved (.answerCost .one none)
  return (← (XMage.roundTripState ready).toOption) == ready) == some true

/-- Ending combat removes its participants and expires its effects before a
scheduled extra combat. Only the new beginning-of-combat trigger is collected. -/
theorem ending_combat_skips_steps : (do
    let ops : List (Instruction []) := [.additionalPhases .controller [.combat],
      .continuousEffect (.controlled (.hasType .creature)) (.stats ⟨2,2⟩) [] .untilEndOfCombat,
      .endEarly .combat]
    let s := position ops [watches (.begins .everyone (.step .endCombat)),
      watches (.begins .everyone (.step .beginCombat))]
    let s := {s with step := .attackers, attackers := [⟨2,0⟩]}
    let exiled ← replay book s passes
    guard (exiled.window == .ending .combat && !exiled.effects.isEmpty && !exiled.attackingCreatures.isEmpty)
    let next ← play? book exiled .finishEnding
    return next.step == .beginCombat && next.effects.isEmpty && next.attackingCreatures.isEmpty &&
      next.waiting.map (·.index) == [1] && next.turnPhases.firstCombat == some (.endedEarly .attackers false)) =
    some true := by decide +kernel

/-- Ending a turn from a cleanup with priority starts cleanup again.
An extra card must be discarded before the game can advance to the next turn. -/
theorem ending_during_cleanup : (do
    let s := position [.endEarly .turn]
    let s := {s with
      step := .cleanup, baseMaximumHandSize := .both 0,
      cards := s.cards ++ [{printed := forest, owner := .one, place := .hand}]}
    let interrupted ← replay book s passes
    let cleanup ← play? book interrupted .finishEnding
    guard (Play.decision cleanup book == .discard .one && cleanup.step == .cleanup)
    let done ← play? book cleanup (.act .one (.discard [⟨3,0⟩]))
    return done.turn == 2 && done.cards[3]?.any (·.place == .graveyard)) = some true := by decide +kernel

end Qedh.Tests.EarlyEnd
