import Qedh.Rules.CR405Stack
import Qedh.Rules.CR506Timing

namespace Qedh

/-- CR 304.5. Instant timing depends only on priority. -/
abbrev HasPriority (v : Situation α) := v.game.window = .priority v.actor

/-- CR 307.5. This window applies to any action with sorcery timing. -/
abbrev MainTiming (v : Situation α) : Prop :=
  HasPriority v ∧ v.game.active = v.actor ∧
  (v.game.phase = .precombatMain ∨ v.game.phase = .postcombatMain) ∧
  v.game.stack.isEmpty = true

def ActionTiming.allows (v : Situation α) : ActionTiming → Bool
  | .provided timing condition => timing.allows v && condition.holds v.board v.actor
  | .asInstant => decide (HasPriority v)
  | .asSorcery => decide (MainTiming v)
  | .duringTurn players => decide (HasPriority v) && players.includes v.actor v.game.active
  | .duringStep step => decide (HasPriority v) && v.game.step == step
  | .afterBlockers => decide (HasPriority v) && CombatTiming.afterBlockers.holds v.game v.actor
  | .combat when => decide (HasPriority v) && when.holds v.game v.actor
  | .duringMain n => decide (HasPriority v) && v.game.turnPhases.mainPhaseNumber? v.game.step.phase == some n

/-- CR 307.5a. Sample the original situation before announcing the spell. -/
def Situation.castRecord (v : Situation α) : CastRecord :=
  {caster := v.actor, window := if MainTiming v then .sorceryTime else .outsideSorceryTime}

theorem Situation.castOutside_iff (v : Situation α) :
    v.castRecord.window = .outsideSorceryTime ↔ ¬ MainTiming v := by
  by_cases h : MainTiming v <;> simp [castRecord, h]

end Qedh
