import Qedh.Types

namespace Qedh

/-- CR 703.1–4. Ordinary turn-based procedures belong to the game. Players
can supply choices within them, including two assignments in combat damage. -/
inductive TurnProcedure | untap | draw | declareAttackers | declareBlockers | combatDamage | cleanup
  deriving DecidableEq, Repr

/-- Procedures required when a position in an ordinary duel begins.
The turn transition and the player decision interface consult this same rule. -/
def TurnStep.turnProcedure? : TurnStep → Option TurnProcedure
  | .untap => some .untap
  | .draw => some .draw
  | .attackers => some .declareAttackers
  | .blockers => some .declareBlockers
  | .firstDamage | .damage => some .combatDamage
  | .cleanup => some .cleanup
  | _ => none

theorem TurnStep.damage_procedure_iff (step : TurnStep) :
    step.turnProcedure? = some .combatDamage ↔ step = .firstDamage ∨ step = .damage := by
  cases step <;> decide

end Qedh
