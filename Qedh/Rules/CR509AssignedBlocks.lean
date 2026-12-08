import Qedh.Rules.CR509Blockers

namespace Qedh

/-- CR 509.3a–d. An instruction can assign a tapped creature or one that
could not have been declared against this attacker. A battle cannot block.
The opposing creature must still be attacking, even if its defender has left. -/
def State.canAssignBlock (s : State α) (b : Board α) (p : Block) : Bool :=
  s.step.phase == .combat && s.attackingCreatures.contains p.attacker &&
    (combatant b s.active p.attacker).isSome && (combatant b s.active.opponent p.blocker).isSome

def CombatState.newBlockPairs (c : CombatState) (pairs : List Block) : List Block :=
  pairs.eraseDups.filter (!c.currentBlocks.contains ·)

theorem CombatState.new_block_pair_iff (c : CombatState) (pairs : List Block) (p : Block) :
    p ∈ c.newBlockPairs pairs ↔ p ∈ pairs ∧ p ∉ c.currentBlocks := by
  simp [newBlockPairs, mem_eraseDups]

/-- CR 509.3. Use the pre-effect position for every occurrence in the batch.
The attacker's two events have the same meaning as for a blocking entrant. -/
def CombatState.assignmentEvents (c : CombatState) (afterBlockers : Bool) (fresh : List Block) : List BlockEvent :=
  let starters := (fresh.map Block.blocker).eraseDups.filter (!c.blockingCreatures.contains ·)
  starters.map .blocks ++ fresh.map .blocksCreature ++ c.blockingEntryEvents afterBlockers fresh

theorem CombatState.blocks_by_effect_iff (c : CombatState) (afterBlockers : Bool) (fresh : List Block) (r : Ref) :
    .blocks r ∈ c.assignmentEvents afterBlockers fresh ↔
      r ∈ fresh.map Block.blocker ∧ r ∉ c.blockingCreatures := by
  simp [assignmentEvents, blockingEntryEvents, mem_eraseDups]

theorem CombatState.blocks_creature_by_effect_iff (c : CombatState) (afterBlockers : Bool) (pairs : List Block) (p : Block) :
    .blocksCreature p ∈ c.assignmentEvents afterBlockers (c.newBlockPairs pairs) ↔
      p ∈ pairs ∧ p ∉ c.currentBlocks := by
  simp [assignmentEvents, blockingEntryEvents, new_block_pair_iff]

theorem CombatState.becomes_blocked_by_effect_iff (c : CombatState) (afterBlockers : Bool) (fresh : List Block) (r : Ref) :
    .becomesBlocked r ∈ c.assignmentEvents afterBlockers fresh ↔
      r ∈ fresh.map Block.attacker ∧ c.statusOfAttacker afterBlockers r = .unblocked := by
  simp [assignmentEvents, blockingEntryEvents, mem_eraseDups]

theorem CombatState.blocked_by_creature_by_effect_iff (c : CombatState) (afterBlockers : Bool) (pairs : List Block) (p : Block) :
    .blockedByCreature p ∈ c.assignmentEvents afterBlockers (c.newBlockPairs pairs) ↔
      p ∈ pairs ∧ p ∉ c.currentBlocks := by
  simp [assignmentEvents, blockingEntryEvents, new_block_pair_iff]

/-- Keep historical pairs across removal. Reactivating one pair does not
restore other assignments or the creature's original combat role. -/
def CombatState.addAssignedBlocks (c : CombatState) (fresh : List Block) : CombatState :=
  let kept := c.assignedBlocks.filter (!fresh.contains ·.pair)
  {c.markBlocked (fresh.map Block.attacker) with assignedBlocks := kept ++ fresh.map fun p => ⟨p,false,false⟩}

def State.assignBlocks [DecidableEq α] (s : State α) (book : Rulebook α) (pairs : List Block) : State α :=
  let board := s.board
  let fresh := s.newBlockPairs (pairs.filter (s.canAssignBlock board))
  if fresh.isEmpty then s else
    let next := {s with toCombatState := s.addAssignedBlocks fresh}
    recordEventBatchOn book board next ((s.assignmentEvents s.pastBlockDeclarationPoint fresh).map GameEvent.blocking)

/-- A historical qualifier still counts a different creature that has since
left combat. The initial selection always uses live blocking relationships. -/
def CombatState.attackersBlockedBy (c : CombatState) (r : Ref) (soleThisCombat : Bool) : List Ref :=
  c.currentBlocks.filterMap fun pair =>
    if pair.blocker == r && (!soleThisCombat || !c.blockPairs.any (fun p => p.attacker == pair.attacker && p.blocker != r))
    then some pair.attacker else none

end Qedh
