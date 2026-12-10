import QedhTests.XMage.Snapshot

namespace Qedh.Tests.AdditionalSteps
open Cards

private def passes : List Move := [.act .one .pass, .act .two .pass]

private def spell (instructions : List (Instruction [])) : Card Text :=
  {printed := {name := "Spell", types := [.instant], abilities := [.text (.spell {instructions})]},
   owner := .one, place := .stack .one}

private def newBeginning : State Text :=
  {step := .postcombatMain, landsPlayed := ⟨1,0⟩, creatureDeathsThisTurn := 2,
   cards := [spell [.additionalPhases .controller [.fullBeginning],
       .continuousEffect (.controlled (.hasType .creature)) (.stats ⟨1,0⟩) [] .untilYourNextTurn],
     {printed := grizzlyBears, owner := .one, place := .battlefield .one, tapped := true},
     {printed := forest, owner := .one, place := .library}]}

/-- A whole additional beginning phase untaps and draws even after the
ordinary first-turn draw was skipped. The creature entered this turn. -/
theorem full_beginning_preserves_turn : (do
    let gained ← replay book newBeginning passes
    let untap ← replay book gained passes
    let upkeep ← play? book untap .finishUntap
    let bear ← upkeep.board.lookup ⟨1,0⟩
    let draw ← replay book upkeep passes
    let ending ← replay book draw passes
    return [untap.step,upkeep.step,draw.step,ending.step] == [.untap,.upkeep,.draw,.endStep] &&
      untap.turnPhases.stepStart == .addedPhase && upkeep.turnPhases.stepStart == .withinPhase &&
      !bear.card.tapped && !canUseTapSymbol .one bear && bear.creatureStats == some ⟨3,2⟩ &&
      ending.turn == 1 && ending.landsPlayed.one == 1 && ending.creatureDeathsThisTurn == 2 &&
      ending.drawsThisTurn.one == 1 && ending.effects.length == 1) = some true := by decide +kernel

private def repeatedUpkeep : State Text :=
  {turn := 2, step := .upkeep, cards := [spell [.addBeginningSteps .controller .afterCurrent [.upkeep]],
    {printed := XMage.reset, owner := .two, place := .hand},
    {printed := {forest with name := "Island", subtypes := [.island]}, owner := .two, place := .battlefield .two},
    {printed := {forest with name := "Island", subtypes := [.island]}, owner := .two, place := .battlefield .two}]}

/-- CR 503.2. Bob has priority and can pay UU in both upkeeps. Reset
becomes castable in the second upkeep, while Alice is still in that phase. -/
theorem cast_after_first_upkeep : (do
    let first ← replay book repeatedUpkeep passes
    let bob ← play? book first (.act .one .pass)
    guard (Play.prepareCast? book bob .two ⟨1,0⟩).isNone
    let second := Play.nextStep book first
    guard (second.reason == .reached && second.state.step == .upkeep &&
      second.state.turnPhases.stepStart == .withinPhase && second.state.turnPhases.completedUpkeeps .upkeep == 1)
    let bob ← play? book second.state (.act .one .pass)
    let move ← Play.prepareCast? book bob .two ⟨1,0⟩
    let cast ← play? book bob move
    return cast.stack.length == 1) = some true := by decide +kernel

/-- CR 500.6, 603.2b. Each inserted beginning phase has one phase
beginning. All its steps have step beginnings, even when two are identical. -/
theorem beginning_occurrences (step : BeginningStep) :
    let pos := step.position
    (TurnBoundary.phase .beginning).matches pos .addedPhase = true ∧
    (TurnBoundary.phase .beginning).matches pos .withinPhase = false ∧
    (TurnBoundary.step pos).matches pos .addedPhase = true ∧
    (TurnBoundary.step pos).matches pos .withinPhase = true ∧
    TurnBoundary.turn.matches pos .addedPhase = false := by cases step <;> decide

/-- CR 500.6, 500.10. Two extra upkeeps after a phase each trigger both
the upkeep and beginning-phase abilities. The turn-start ability stays quiet. -/
theorem each_added_step_starts_its_phase : (do
    let watch := fun boundary => Ability.text (AbilityText.triggered (.begins .everyone boundary) {})
    let observer := {grizzlyBears with abilities := [watch (.phase .beginning), watch (.step .upkeep), watch .turn]}
    let initial : State Text := {step := .postcombatMain, cards := [
      spell [.addStepsAfterPhase .controller .upkeep (.constant 2)],
      {printed := observer, owner := .one, place := .battlefield .one}]}
    let first ← replay book initial (passes ++ passes)
    let finish := fun (s : State Text) => replay book s
      (.stackTriggers .one (s.waiting.map (fun t => .plain t.id)) :: passes ++ passes ++ passes)
    let second ← finish first
    let ending ← finish second
    return [first.step,second.step,ending.step] == [.upkeep,.upkeep,.endStep] &&
      [first.waiting.length,second.waiting.length,ending.waiting.length] == [2,2,0] &&
      first.priorityHolder? book == none && second.priorityHolder? book == none &&
      ending.turnPhases.completedUpkeeps ending.step == 3 && ending.drawsThisTurn.one == 0) =
    some true := by decide +kernel

#guard (do
  let resolved ← replay book newBeginning passes
  let started ← replay book resolved passes
  let saved ← (XMage.roundTripState started).toOption
  return saved == started && play? book saved .finishUntap == play? book started .finishUntap) == some true

-- An old next-turn deadline used the beginning-phase encoding. A new
-- phase-only deadline remains distinguishable even inside an instruction.
#guard (do
  let endpoint : DurationEndpoint := ⟨.begins (.phase .beginning),.controller,.any⟩
  let fields ← (Lean.toJson endpoint).getObj?
  let legacy : DurationEndpoint ← Lean.fromJson? (.obj (fields.erase "phaseOnly"))
  let instruction : Instruction [] := .continuousEffect .source (.stats ⟨1,0⟩) [] (.until endpoint)
  let saved : Instruction [] ← Lean.fromJson? (Lean.toJson instruction)
  return legacy == DurationEndpoint.yourNextTurn && saved == instruction).toOption == some true

#guard (do
  let event := GameEvent.stepBegan .two .upkeep
  let fields ← ((← (Lean.toJson event).getObjVal? "stepBegan").getObj?)
  let old := Lean.Json.mkObj [("stepBegan", .obj ((fields.erase "start").erase "priorUpkeeps"))]
  let restored : GameEvent ← Lean.fromJson? old
  let phases := ({} : TurnPhases)
  let original ← (Lean.toJson phases).getObj?
  let schedule : TurnPhases ← Lean.fromJson? (.obj ((original.erase "upkeepsEnded").erase "beginning"))
  return restored == event && schedule == phases).toOption == some true

end Qedh.Tests.AdditionalSteps
