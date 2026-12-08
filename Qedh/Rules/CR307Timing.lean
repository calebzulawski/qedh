import Qedh.Rules.CR405Stack
import Qedh.Rules.CR506Combat

namespace Qedh

/-- CR 304.5. Instant timing depends only on priority. -/
abbrev HasPriority (v : Situation α) := v.game.window = .priority v.actor

/-- CR 307.5. This window applies to any action with sorcery timing. -/
abbrev MainTiming (v : Situation α) : Prop :=
  HasPriority v ∧ v.game.active = v.actor ∧
  (v.game.phase = .precombatMain ∨ v.game.phase = .postcombatMain) ∧
  v.game.stack.isEmpty = true

def ActionTiming.allows (v : Situation α) : ActionTiming → Bool
  | .asInstant => decide (HasPriority v)
  | .asSorcery => decide (MainTiming v)
  | .duringStep step => decide (HasPriority v) && v.game.step == step
  | .afterBlockers => decide (HasPriority v) && v.game.afterBlockers

/-- CR 307.5a. Sample the original situation before announcing the spell. -/
def Situation.castRecord (v : Situation α) : CastRecord :=
  ⟨v.actor, if MainTiming v then .sorceryTime else .outsideSorceryTime⟩

theorem Situation.castOutside_iff (v : Situation α) :
    v.castRecord.window = .outsideSorceryTime ↔ ¬ MainTiming v := by
  by_cases h : MainTiming v <;> simp [castRecord, h]

end Qedh
