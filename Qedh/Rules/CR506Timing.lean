import Qedh.Rules.CR506Combat

namespace Qedh

/-- CR 506.8a/b/e/f. Within combat the step itself determines the boundary.
An empty declaration still occurs. Skipping a step gives it no "after" window. -/
def CombatLimit.inCombat (s : State α) : CombatLimit → Bool
  | .before .combat | .after .combat | .after .endOfCombatStep => false
  | .before .attackersDeclared => s.step == .beginCombat
  | .after .attackersDeclared =>
    s.step != .beginCombat && (s.step != .attackers || s.window != .turnAction)
  | .before .blockersDeclared => [.beginCombat,.attackers].contains s.step
  | .after .blockersDeclared => s.afterBlockers
  | .before .damageStep => [.beginCombat,.attackers,.blockers].contains s.step
  | .after .damageStep =>
    !s.skippedBlockers && (s.step == .endCombat || (s.step == .damage && !s.firstStrikers.isEmpty))
  | .before .endOfCombatStep => s.step != .endCombat

private def CombatLimit.beforeCombat : CombatLimit → Bool
  | .before _ => true
  | .after _ => false

private def CombatLimit.afterCombat (blockers : Bool) : CombatLimit → Bool
  | .before _ => false
  | .after .blockersDeclared | .after .damageStep => blockers
  | .after _ => true

/-- CR 506.8c–e. An unrestricted before/after clause follows the first combat
even after a second combat begins. A skipped combat closes a before window at
the end of the precombat main phase. -/
def CombatLimit.firstThisTurn (s : State α) (limit : CombatLimit) : Bool :=
  match s.currentTurnPhases.firstCombat with
  | some (.endedEarly step skipped) => match limit with
    | .before _ => false
    | .after .combat => true
    | .after .attackersDeclared => step != .beginCombat
    | .after .blockersDeclared => !skipped && [.blockers,.firstDamage,.damage,.endCombat].contains step
    | .after .damageStep => !skipped && [.firstDamage,.damage,.endCombat].contains step
    | .after .endOfCombatStep => step == .endCombat
  | some (.played blockers) => limit.afterCombat blockers
  | some .unrecordedBlocks => limit.afterCombat false
  | some .skipped =>
    limit.beforeCombat && (s.step == .precombatMain ||
      (s.turnPhases.plan.any (·.mainsBegun == 0)) || s.step.phase == .beginning)
  | none =>
    match s.step.phase with
    | .combat => limit.inCombat s
    | .beginning | .precombatMain => limit.beforeCombat
    | .postcombatMain => if s.turnPhases.plan.isSome then limit.beforeCombat else limit.afterCombat false
    | .ending => limit.afterCombat false

/-- CR 506.8. This is a restriction on the time of play. The caller supplies
the separate permission to take the action, including any priority requirement. -/
def CombatTiming.holds (s : State α) (actor : Player) (when : CombatTiming) : Bool :=
  match when.during with
  | none => when.limit.all (CombatLimit.firstThisTurn s)
  | some players => players.includes actor s.active && s.step.phase == .combat &&
      when.limit.all (CombatLimit.inCombat s)

theorem CombatTiming.during_iff (s : State α) (actor : Player) (players : RelativePlayers)
    (limit : Option CombatLimit) :
    (CombatTiming.mk (some players) limit).holds s actor = true ↔
      players.includes actor s.active = true ∧ s.step.phase = .combat ∧
      ∀ l ∈ limit, l.inCombat s = true := by
  cases limit <;> simp [holds, Bool.and_eq_true, and_assoc]

theorem CombatLimit.after_first_combat (s : State α) (l : CombatLimit) (b : Bool)
    (first : s.currentTurnPhases.firstCombat = some (.played b)) :
    l.firstThisTurn s = l.afterCombat b := by simp [firstThisTurn, first]

end Qedh
