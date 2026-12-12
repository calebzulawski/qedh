import Qedh.Rules.CR500Turn

namespace Qedh

/-- CR 725.1a–b, 725.2a–b/g. Discard earlier triggers before observing the
simultaneous stack departure. An exiled ability retains its identity until the check. -/
def beginEarlyEnd [DecidableEq α] (book : Rulebook α) (s : State α) (part : EarlyEnd) : State α :=
  if part == .combat && s.step.phase != .combat then s else
    let spells := s.stack.filterMap fun | .spell o => some o.ref | .ability _ => none
    let cleared := {s with
      waiting := [], placingTriggerIds := [], stackAbilities := [], durationWatches := s.durationWatches.filter (·.resolving)
      exiledAbilities := s.exiledAbilities ++ s.stackAbilities,
      endingAfterResolution := some (if s.endingAfterResolution == some .turn then .turn else part)}
    exileTogether book cleared spells

theorem endCombat_outside_combat [DecidableEq α] (book : Rulebook α) (s : State α)
    (outside : s.step.phase ≠ .combat) : beginEarlyEnd book s .combat = s := by
  simp [beginEarlyEnd, outside]

/-- CR 725.1d/2d. Keep the actual history of the first combat, including
which steps were reached. An inserted phase can follow an interrupted combat. -/
def EarlyEnd.destination (part : EarlyEnd) (s : State α) : TurnStep × TurnPhases :=
  let phases := s.currentTurnPhases
  let phases := if s.step.phase == .combat then
    {phases with firstCombat := phases.firstCombat.orElse fun _ => some (.endedEarly s.step s.skippedBlockers)}
    else if part == .turn && [.beginning, Phase.precombatMain].contains s.step.phase then
      {phases with firstCombat := phases.firstCombat.orElse fun _ => some .skipped}
    else phases
  match part with
  | .turn => (.cleanup, {phases with beginning := none, plan := some ⟨(phases.plan.getD (.ordinary s.step.phase)).mainsBegun, []⟩})
  | .combat => phases.advance s.active .endCombat .postcombatMain s.skippedBlockers

theorem ending_turn_destination (s : State α) : (EarlyEnd.turn.destination s).1 = .cleanup := rfl

/-- CR 725.1c/2c. State-based actions are the only checkpoint work here.
Priority and the announcement of waiting triggers both require a later window. -/
theorem ending_checkpoint [DecidableEq α] (book : Rulebook α) (s : State α) (part : EarlyEnd)
    (atCheck : s.procedure = .openWindow (.ending part)) :
    s.priorityCheckpoint? book = none ∧ s.stateBasedBatch? book =
      (if (pending s book).isEmpty then none else some (pending s book)) := by
  simp [State.stateBasedBatch?, State.priorityCheckpoint?, atCheck, GameProcedure.priorityDue?]

/-- CR 725.1c–f, 725.2c–f. Wait for the state-based batches and their choices.
Only the destination begins, so skipped steps produce no triggers. -/
def finishEarlyEnd? [DecidableEq α] (book : Rulebook α) (s : State α) : Option (State α) := do
  let .openWindow (.ending part) := s.procedure | none
  guard ((pending s book).isEmpty)
  let (step, phases) := part.destination s
  let phases := phases.recordStepEnd s.turnPhases s.step
  let left := (s.finishStateBasedCheck.leaveStep (part == .combat || s.step.phase != .ending)).observeStateTriggers book
  let entered : State α := {left with
    step, turnPhases := phases, passed := false, toCombatState := {}
    window := .priority s.active}
  return beginScheduledActions book (entered.observeBoundary (.begins step phases.stepStart)) step

theorem earlyEnd_waits_for_state_based_actions [DecidableEq α] (book : Rulebook α) (s : State α)
    (part : EarlyEnd) (atCheck : s.procedure = .openWindow (.ending part)) (work : pending s book ≠ []) :
    finishEarlyEnd? book s = none := by
  simp [finishEarlyEnd?, atCheck, work, guard, failure]

end Qedh
