import Qedh.Model

namespace Qedh

/-- CR 701.15a–d. The controller of the resolving spell or ability is fixed
when it goads the permanent. Reapplying that player's designation has no effect. -/
def Card.goad (card : Card α) (p : Player) : Card α :=
  if card.combatEffects.contains (.goadedBy p) then card
  else {card with combatEffects := .goadedBy p :: card.combatEffects}

theorem Card.goad_idempotent (card : Card α) (p : Player) :
    (card.goad p).goad p = card.goad p := by
  unfold goad
  split <;> simp_all

def CombatEffect.requirements : CombatEffect → Player × List CombatRequirement
  | .thisTurn p rule => (p, [rule])
  | .goadedBy p => (p, [.attack .thisObject, .attack .thisObject (.player .opponents)])
  | .detainedBy p => (p, [])

def CombatEffect.expiresOnTurn (p : Player) : CombatEffect → Bool
  | .goadedBy who | .detainedBy who => p == who
  | .thisTurn .. => false

def CombatEffect.expiresAtCleanup : CombatEffect → Bool
  | .thisTurn .. => true
  | .goadedBy _ | .detainedBy _ => false

end Qedh
