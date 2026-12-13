import Qedh.Rules.CR117Priority

namespace Qedh

variable {α : Type}

/-- CR 505.1b, 506.8d. A new turn starts a fresh count of main phases
and a fresh first combat. Each player's unused combat skips carry over. -/
theorem enterUntap_resets_phase_history (s : State α) (p : Player) (turn : Nat) :
    (enterUntap s p turn).turnPhases = {skipCombats := s.turnPhases.skipCombats} := by
  simp only [enterUntap, State.boundary_preserves_phase_history]

/-- CR 500.2. Emptying the stack permits the step to end only when both
players have passed. A pass on a nonempty stack can never end the step. -/
theorem pass_ends_step_iff (s : State α) (p : Player) :
    (describePass s p).result = .endStep s.step ↔ s.passed = true ∧ s.stack = [] := by
  cases h : s.passed <;> cases top : s.stack <;> simp [describePass, passOutcome, h, top]

private theorem event_position [DecidableEq α] (book : Rulebook α) (s : State α) (e : GameEvent) :
    (recordEvent book s e).step = s.step ∧ (recordEvent book s e).window = s.window := ⟨rfl,rfl⟩

/-- CR 505.6, 507.2, 511.1, 513.1. Entering a main phase, beginning of
combat, end of combat, or end step makes the active player due priority.
State-based actions and waiting triggers are checked before it is granted. -/
theorem ordinary_priority_entry [DecidableEq α] (book : Rulebook α) (s : State α) (next : TurnStep)
    (ordinary : s.turnPhases.plan = none ∧ s.turnPhases.skipCombats s.active = 0 ∧ s.turnPhases.beginning = none)
    (fromStep : (s.step, next) ∈ [(TurnStep.draw, .precombatMain), (.endCombat, .postcombatMain),
      (.precombatMain, .beginCombat), (.damage, .endCombat), (.postcombatMain, .endStep)]) :
    (advanceStep s book).step = next ∧ (advanceStep s book).window = .priority s.active := by
  have plan : s.currentTurnPhases.plan = none := by
    unfold State.currentTurnPhases; split <;> exact ordinary.1
  have skips : s.currentTurnPhases.skipCombats s.active = 0 := by
    unfold State.currentTurnPhases; split <;> exact ordinary.2.1
  have steps : s.currentTurnPhases.beginning = none := by
    unfold State.currentTurnPhases; split <;> exact ordinary.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at fromStep
  rcases fromStep with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
    simp (config := {decide := true}) [advanceStep, advanceFromStep, beginScheduledActions, h, TurnStep.following, TurnStep.turnProcedure?,
      TurnPhases.ordinary_successor _ _ _ _ _ plan skips steps, (event_position ..).1, (event_position ..).2,
      (State.addMainPhaseLore_preservesTurnPosition ..).1, (State.addMainPhaseLore_preservesTurnPosition ..).2]

/-- CR 500.12. Every recorded event belongs to a concrete position in a
phase of the current turn, including events during automatic turn actions. -/
theorem State.event_has_phase [DecidableEq α] (book : Rulebook α) (s : State α) (event : GameEvent) :
    (recordEvent book s event).turn = s.turn ∧ (recordEvent book s event).step = s.step ∧
    (recordEvent book s event).phase = s.step.phase := ⟨rfl, rfl, rfl⟩

/-- CR 513.2. Registering during the end step leaves priority and the
waiting triggers alone. Only a subsequent beginning can fire the ability. -/
theorem State.register_at_end_step (s : State α) (origin : StackObject α)
    (who : RelativePlayers) (body : AbilityBody) (h : s.step = .endStep) :
    let next := s.registerDelayed origin (.begins who (.step .endStep)) .once body
    next.step = .endStep ∧ next.window = s.window ∧ next.waiting = s.waiting ∧
    next.stack = s.stack := by
  unfold registerDelayed
  split <;> exact ⟨h, rfl, rfl, rfl⟩

end Qedh
