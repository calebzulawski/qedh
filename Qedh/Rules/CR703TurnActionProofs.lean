import Qedh.Play
import Qedh.Rules.CR704CheckpointProofs

namespace Qedh

/-- With no numerical limits, the player must choose every compulsory object
and may choose any subset of the optional ones. The order is immaterial. -/
theorem UntapOffer.unrestricted (mandatory optional chosen : List Ref) :
    (UntapOffer.mk mandatory optional []).Legal chosen ↔
      chosen.Nodup ∧ chosen ⊆ mandatory ++ optional ∧ mandatory ⊆ chosen := by
  simp [Legal, withinLimits]
  exact fun _ _ => ⟨fun h _ hr => h _ hr, fun h _ hr => h hr⟩

/-- CR 703.1a. A beginning-of-step or beginning-of-phase ability observes
the event independently of the procedure the rules perform there. -/
theorem Trigger.begins_matches (b : Board α) (source : Object α) (who : RelativePlayers)
    (boundary : TurnBoundary) (active : Player) (step : TurnStep)
    (start := StepStart.ordinary) (priorUpkeeps := 0) :
    Trigger.matches b source (.begins who boundary) (.stepBegan active step start priorUpkeeps) =
      (who.includes source.controllerOrOwner active && boundary.matches step start) := by
  let watched := who.includes source.controllerOrOwner active && boundary.matches step start
  change (!(if watched then [GameEvent.stepBegan active step start priorUpkeeps] else []).isEmpty) = watched
  cases watched <;> rfl

/-- CR 703.3. Even a nonempty state-based batch or a waiting trigger must
wait while players are supplying the choices for a turn-based action. -/
theorem State.turn_action_before_priority [DecidableEq α] (s : State α) (book : Rulebook α)
    (w : s.window = .turnAction ∨ ∃ announced, s.window = .assignBlockerDamage announced)
    (p : Player) (choices : List TriggerChoice) :
    s.priorityHolder? book = none ∧ play? book s (.stateBased []) = none ∧
    play? book s (.stackTriggers p choices) = none := by
  apply State.closed_checkpoint
  rcases w with w | ⟨_, w⟩ <;> simp [w, Window.checksState]

/-- CR 703.4i–k. The procedure identifies the player responsible for the
declaration. Neither declaring nor assigning damage needs priority. -/
theorem Play.combat_turn_decisions [DecidableEq α] (book : Rulebook α) (s : State α)
    (waiting : s.procedure = .openWindow .turnAction) :
    (s.step = .attackers → decision s book = .attackers s.active) ∧
    (s.step = .blockers → decision s book = .blockers s.active.opponent) ∧
    (s.step.turnProcedure? = some .combatDamage → decision s book = .damage s.active) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [decision, waiting, h, TurnStep.turnProcedure?]
  · simp [decision, waiting, h, TurnStep.turnProcedure?]
  · simp [decision, waiting, h]

/-- CR 502.3. Automatic play stops for a real untap choice. -/
theorem Play.offers_untap [DecidableEq α] (s : State α) (book : Rulebook α)
    (turnAction : s.procedure = .openWindow .turnAction) (untap : s.step = .untap)
    (choice : (s.untapOffer book).forced? = none) :
    decision s book = .chooseUntap s.active (s.untapOffer book) := by
  simp [decision, turnAction, untap, TurnStep.turnProcedure?, choice]

end Qedh
