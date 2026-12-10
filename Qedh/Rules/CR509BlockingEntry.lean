import Qedh.Rules.CR506Combat

namespace Qedh

/-- CR 506.3a/e/f, 509.4a/b. Use the prospective creature's controller and
the actual defender. Declaration costs, evasion and tap status play no part. -/
def State.entryBlockOptions (s : State α) (board : Board α) (entrant : Ref) (request : EntryBlock) : List Ref := Id.run do
  if s.step.phase != .combat || (combatant board s.active.opponent entrant).isNone then return []
  let eligible := s.attackingCreatures.filter fun r =>
    (combatant board s.active r).isSome &&
      (defendingTarget s board r).bind (Target.defendingPlayer? board) == some s.active.opponent
  match request with
  | .choose => return eligible
  | .specified r => return r.toList.filter eligible.contains

/-- CR 509.3c/d, 509.4. The whole batch shares the prior blocked status.
Each pair has its own occurrence. The entrants never performed a block. -/
def CombatState.blockingEntryEvents (c : CombatState) (afterBlockers : Bool) (pairs : List Block) : List BlockEvent :=
  let attackers := (pairs.map Block.attacker).eraseDups
  let unblocked := attackers.filter fun r => c.statusOfAttacker afterBlockers r == .unblocked
  unblocked.map .becomesBlocked ++ pairs.map .blockedByCreature

def CombatState.addBlockingEntrants (c : CombatState) (pairs : List Block) : CombatState :=
  {c.markBlocked (pairs.map Block.attacker) with
    enteringBlocks := c.enteringBlocks ++ pairs
    assignedBlocks := c.blockPairsAfterDeclarationOrEntry pairs}

theorem CombatState.blocking_entry_preserves_declaration (c : CombatState) (pairs : List Block) :
    (c.addBlockingEntrants pairs).declaredBlockers = c.declaredBlockers := rfl

theorem CombatState.blocking_entry_pair_iff (c : CombatState) (afterBlockers : Bool)
    (pairs : List Block) (p : Block) :
    .blockedByCreature p ∈ c.blockingEntryEvents afterBlockers pairs ↔ p ∈ pairs := by
  simp [blockingEntryEvents]

theorem CombatState.blocking_entry_role_iff (c : CombatState) (afterBlockers : Bool)
    (pairs : List Block) (r : Ref) :
    .becomesBlocked r ∈ c.blockingEntryEvents afterBlockers pairs ↔
      r ∈ pairs.map Block.attacker ∧ c.statusOfAttacker afterBlockers r = .unblocked := by
  simp [blockingEntryEvents, mem_eraseDups]

theorem CombatState.blocking_entry_never_blocked (c : CombatState) (afterBlockers : Bool)
    (pairs : List Block) (r : Ref) (p : Block) :
    .blocks r ∉ c.blockingEntryEvents afterBlockers pairs ∧
    .blocksCreature p ∉ c.blockingEntryEvents afterBlockers pairs := by
  simp [blockingEntryEvents]

end Qedh
