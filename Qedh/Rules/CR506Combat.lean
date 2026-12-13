import Qedh.List
import Qedh.Rules.CR310Battles
import Qedh.Rules.CR613Layers

namespace Qedh

/-- CR 506.2, 508.1b. A duel attack can be directed at the opponent, a
planeswalker they control or a battle they protect. -/
def legalDefender (b : Board α) (p : Player) : Target → Bool
  | .ability _ => false
  | .player who => who == p.opponent
  | .object r => (b.lookup r).any (·.defendingPlayer? == some p.opponent)

def combatant (b : Board α) (p : Player) (r : Ref) : Option (Object α) :=
  (b.lookup r).filter fun o => o.zone == .battlefield && o.values.controller == some p &&
    o.values.face.types.contains .creature && !o.values.face.types.contains .battle

def CombatState.originalAttackers (c : CombatState) :=
  c.attackers ++ c.enteredAttackers.filter (!c.attackers.contains ·)

def CombatState.allAttackers (c : CombatState) :=
  c.originalAttackers ++ c.assignedAttackers.filter (!c.originalAttackers.contains ·)

def CombatState.attackingCreatures (c : CombatState) :=
  let original := c.originalAttackers.filter (!c.removedCreatures.contains ·)
  original ++ c.assignedAttackers.filter (!original.contains ·)

/-- CR 508.8 counts participation even when the last creature has already left. -/
def CombatState.hadAttackers (c : CombatState) := !c.attackers.isEmpty || !c.enteredAttackers.isEmpty

def CombatState.addAttackingEntrant (c : CombatState) (r : Ref) (target : Target) : CombatState :=
  {c with enteredAttackers := c.enteredAttackers ++ [r]
          attackedPermanents := match target with
            | .object defender => c.attackedPermanents ++ [⟨r,defender,false⟩]
            | _ => c.attackedPermanents}

/-- Entering attacking cannot increase the number of creatures that attacked. -/
theorem CombatState.entrant_does_not_declare (c : CombatState) (r : Ref) (t : Target) :
    (c.addAttackingEntrant r t).attackers = c.attackers := rfl

def Board.destinationsDefendedBy (b : Board α) (defender : Player) : List Target :=
  .player defender :: b.filterMap fun o =>
    if o.defendingPlayer? == some defender then some (.object o.ref) else none

def Board.attackDestinations (b : Board α) (p : Player) := b.destinationsDefendedBy p.opponent

def State.attackDestinations (s : State α) := s.board.attackDestinations s.active

/-- CR 506.3a–d/f, 508.4. Check the entrant's prospective characteristics
and the defenders available in this combat. A missing specified defender
leaves the creature outside combat. -/
def State.entryAttackOptions (s : State α) (prospective : Board α) (entrant : Ref)
    (request : EntryAttack) : List Target :=
  if s.step.phase != .combat || (combatant prospective s.active entrant).isNone then [] else
    match request with
    | .choose => s.attackDestinations
    | .specified target => target.toList.filter (legalDefender s.board s.active)

theorem State.specified_entry_defender_iff (s : State α) (prospective : Board α) (r : Ref)
    (target : Option Target) (t : Target) :
    t ∈ s.entryAttackOptions prospective r (.specified target) ↔
      s.step.phase = .combat ∧ (combatant prospective s.active r).isSome = true ∧
        target = some t ∧ legalDefender s.board s.active t = true := by
  cases h : combatant prospective s.active r <;> cases target <;>
    by_cases phase : s.step.phase = .combat <;> simp [entryAttackOptions, h, phase] <;> grind

theorem mem_attackDestinations_of_legal {b : Board α} (h : legalDefender b p t = true) : t ∈ b.attackDestinations p := by
  cases t with
  | ability _ => contradiction
  | player who =>
    have := eq_of_beq h
    simp [Board.attackDestinations, Board.destinationsDefendedBy, this]
  | object r =>
    obtain ⟨o,found,legal⟩ := (Option.any_eq_true _ _).mp h
    have refEq : o.ref = r := eq_of_beq (List.find?_some (p := fun (x : Object α) => x.ref == r) found)
    exact List.mem_cons_of_mem _ (List.mem_filterMap.mpr
      ⟨o,List.mem_of_find?_eq_some found,by simp [legal,refEq]⟩)

theorem combatant_on_field {b : Board α} (found : combatant b p r = some o) :
    o ∈ b ∧ o.ref = r ∧ o.zone = .battlefield ∧ o.values.controller = some p ∧
    o.values.face.types.contains .creature = true := by
  obtain ⟨hit,ok⟩ := Option.filter_eq_some_iff.mp found
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨List.mem_of_find?_eq_some hit, eq_of_beq (List.find?_some (p := fun (x : Object α) => x.ref == r) hit),
    ok.1.1.1, ok.1.1.2, ok.1.2⟩

def CombatState.declaredBlockers (c : CombatState) := (c.blocks.map Block.blocker).eraseDups

def CombatState.originalBlockPairs (c : CombatState) :=
  c.blocks ++ c.enteringBlocks.filter (!c.blocks.contains ·)

/-- Every distinct pair that has blocked this combat, including ended assignments. -/
def CombatState.blockPairs (c : CombatState) :=
  let original := c.originalBlockPairs
  original ++ (c.assignedBlocks.map AssignedBlock.pair).filter (!original.contains ·)

def CombatState.allBlockers (c : CombatState) := (c.blockPairs.map Block.blocker).eraseDups

def CombatState.blockingCreatures (c : CombatState) :=
  let original := (c.originalBlockPairs.map Block.blocker).eraseDups.filter (!c.removedCreatures.contains ·)
  let assigned := c.assignedBlocks.filterMap fun a => if a.blockerRemoved then none else some a.pair.blocker
  original ++ assigned.eraseDups.filter (!original.contains ·)

/-- CR 506.5. “Attacks/blocks alone” counts declarations. “Is attacking/
blocking alone” counts current participants. A blocker can block several
creatures and still be the only creature declared as a blocker. -/
def CombatState.attacksAlone (c : CombatState) (r : Ref) := c.attackers == [r]
def CombatState.isAttackingAlone (c : CombatState) (r : Ref) := c.attackingCreatures == [r]
def CombatState.blocksAlone (c : CombatState) (r : Ref) := c.declaredBlockers == [r]
def CombatState.isBlockingAlone (c : CombatState) (r : Ref) := c.blockingCreatures == [r]

/-- Block declarations determine blocked status even when every blocker has left. -/
def CombatState.wasBlocked (c : CombatState) (r : Ref) :=
  !c.unblockedByEffects.contains r && (c.blockedByEffects.contains r || c.blocks.any (·.attacker == r))

/-- CR 509.1h. A later instruction sets the status independently of which
participants remain and independently of the original declaration. -/
def CombatState.markBlocked (c : CombatState) (refs : List Ref) : CombatState :=
  {c with blockedByEffects := (c.blockedByEffects ++ refs).eraseDups
          unblockedByEffects := c.unblockedByEffects.filter (!refs.contains ·)}

def CombatState.markUnblocked (c : CombatState) (refs : List Ref) : CombatState :=
  {c with unblockedByEffects := (c.unblockedByEffects ++ refs).eraseDups
          blockedByEffects := c.blockedByEffects.filter (!refs.contains ·)}

def State.pastBlockDeclarationPoint (s : State α) : Bool :=
  match s.step with
  | .blockers => s.window != .turnAction
  | .firstDamage | .damage | .endCombat => true
  | _ => false

/-- CR 506.8f/g. An actual declaration, including an empty one, opens this
timing window. Entering unblocked at the end of a skipped combat does not. -/
def State.afterBlockers (s : State α) := s.pastBlockDeclarationPoint && !s.skippedBlockers

def CombatState.statusOfAttacker (c : CombatState) (afterBlockers : Bool) (r : Ref) : BlockStatus :=
  if c.wasBlocked r then .blocked else if afterBlockers || c.unblockedByEffects.contains r then .unblocked else .undetermined

def State.blockStatus? (s : State α) (r : Ref) : Option BlockStatus :=
  if s.attackingCreatures.contains r then some (s.statusOfAttacker s.pastBlockDeclarationPoint r) else none

/-- A blocker can remain in combat after the attacker it blocked was removed. -/
def CombatState.currentBlocks (c : CombatState) : List Block :=
  let original := c.originalBlockPairs.filter fun p => !c.removedCreatures.contains p.attacker && !c.removedCreatures.contains p.blocker
  let assigned := c.assignedBlocks.filterMap fun a => if a.blockerRemoved || a.attackerRemoved then none else some a.pair
  original ++ assigned.filter (!original.contains ·)

/-- Track a new blocking relationship independently of either creature's earlier roles. -/
def CombatState.renewBlockPairs (c : CombatState) (pairs : List Block) : List AssignedBlock :=
  c.assignedBlocks.filter (!pairs.contains ·.pair) ++ pairs.map fun p => ⟨p,false,false⟩

/-- A declared or entering blocker can encounter a creature that previously left combat.
Its new relationship starts live even though the earlier removal stays in the history. -/
def CombatState.blockPairsAfterDeclarationOrEntry (c : CombatState) (pairs : List Block) : List AssignedBlock :=
  c.renewBlockPairs (pairs.filter fun p => c.removedCreatures.contains p.attacker || c.removedCreatures.contains p.blocker)

/-- Apply a loss of participation independently to each role. Losing an attacked
permanent never redirects its attackers to the player. -/
def CombatState.retain (c : CombatState) (attacker blocker defender : Ref → Bool) : CombatState :=
  let lost := c.allAttackers.filter (fun r => !attacker r) ++ (c.originalBlockPairs.map Block.blocker).filter (fun r => !blocker r)
  {c with removedCreatures := (c.removedCreatures ++ lost).eraseDups
          assignedAttackers := c.assignedAttackers.filter attacker
          assignedBlocks := c.assignedBlocks.map fun a =>
            {a with blockerRemoved := a.blockerRemoved || !blocker a.pair.blocker
                    attackerRemoved := a.attackerRemoved || !attacker a.pair.attacker}
          attackedPermanents := c.attackedPermanents.map fun a =>
            {a with defenderRemoved := a.defenderRemoved || !defender a.defender}}

/-- CR 506.4. An explicit removal applies to every role held by each named permanent. -/
def CombatState.remove (c : CombatState) (refs : List Ref) : CombatState :=
  let keep := fun r => !refs.contains r
  c.retain keep keep keep

/-- CR 506.4a–d. Observe the characteristics relevant to continued participation.
Tap status, evasion, haste and declaration restrictions play no part here. -/
def State.observedCombat (s : State α) : CombatState :=
  if !s.hadAttackers && s.assignedAttackers.isEmpty && s.blocks.isEmpty && s.enteringBlocks.isEmpty && s.assignedBlocks.isEmpty && s.attackedPermanents.isEmpty then s.toCombatState else
    let b := s.board
    s.retain (fun r => (combatant b s.active r).isSome)
      (fun r => (combatant b s.active.opponent r).isSome) (fun r => legalDefender b s.active (.object r))

/-- CR 506.4/e. Observe changes to a permanent that was already being
attacked. A controller change removes even a Siege whose protector did not
change. A dual-typed defender can continue through either remaining role. -/
def State.observeAttackedPermanents (prior next : State α) : CombatState :=
  let combat := next.observedCombat
  if prior.attackedPermanents.isEmpty || combat.attackedPermanents.isEmpty then combat else
    let before := prior.board
    let after := next.board
    {combat with attackedPermanents := combat.attackedPermanents.map fun a => Id.run do
      if a.defenderRemoved || !prior.attackedPermanents.any (fun old =>
          !old.defenderRemoved && old.attacker == a.attacker && old.defender == a.defender) then return a
      let some old := before.lookup a.defender | return a
      let some cur := after.lookup a.defender | return {a with defenderRemoved := true}
      let shared := [CardType.battle,.planeswalker].any fun t =>
        old.values.face.types.contains t && cur.values.face.types.contains t
      return {a with defenderRemoved := !shared || old.values.controller != cur.values.controller ||
        old.card.protector != cur.card.protector}}

def State.observedDefenders (s : State α) := s.observedCombat.attackedPermanents

theorem CombatState.removal_persists (c : CombatState) (r : Ref) (gone : r ∈ c.removedCreatures)
    (attacker blocker defender : Ref → Bool) : r ∈ (c.retain attacker blocker defender).removedCreatures := by
  simp [retain, mem_eraseDups, gone]

theorem CombatState.removed_is_not_attacking (c : CombatState) (r : Ref) (gone : r ∈ c.removedCreatures)
    (noNewRole : r ∉ c.assignedAttackers) :
    r ∉ c.attackingCreatures := by simp [attackingCreatures, gone, noNewRole]

theorem CombatState.removed_is_not_blocking (c : CombatState) (r : Ref) (gone : r ∈ c.removedCreatures)
    (noNewRole : ∀ a ∈ c.assignedBlocks, a.pair.blocker = r → a.blockerRemoved = true) :
    r ∉ c.blockingCreatures := by
  simp only [blockingCreatures, List.mem_append, List.mem_filter, Bool.not_eq_true',
    mem_eraseDups, List.mem_filterMap]
  simp_all
  grind

theorem CombatState.remove_attacker (c : CombatState) (r : Ref) (attacks : r ∈ c.attackers)
    (refs : List Ref) (removed : r ∈ refs) : r ∉ (c.remove refs).attackingCreatures := by
  apply removed_is_not_attacking
  · simp [remove, retain, mem_eraseDups, allAttackers, originalAttackers, attacks, removed]
  · simp [remove, retain, removed]

theorem CombatState.blocked_survives_removal (c : CombatState) (refs : List Ref) (r : Ref) :
    (c.remove refs).wasBlocked r = c.wasBlocked r := rfl

def defendingTarget (s : State α) (b : Board α) (r : Ref) : Option Target := do
  guard (s.attackingCreatures.contains r)
  match s.attackedPermanents.find? (·.attacker == r) with
  | none => some (.player s.active.opponent)
  | some a => if !a.defenderRemoved && legalDefender b s.active (.object a.defender) then some (.object a.defender) else none

theorem removed_defender_stays_absent (s : State α) (b : Board α) (r : Ref) (a : PermanentAttack)
    (found : s.attackedPermanents.find? (·.attacker == r) = some a) (removed : a.defenderRemoved = true) :
    defendingTarget s b r = none := by
  simp [defendingTarget, found, removed]

/-- CR 508.5. A battle can be protected by someone other than its controller. -/
def Target.defendingPlayer? (b : Board α) : Target → Option Player
  | .player p => some p
  | .object r => (b.lookup r).bind Object.defendingPlayer?
  | .ability _ => none

def State.defendingPlayerFor? (s : State α) (r : Ref) : Option Player :=
  if s.attackingCreatures.contains r then
    let b := s.board
    (defendingTarget s b r).bind (Target.defendingPlayer? b)
  else (s.lastDefendingPlayers.lookup r).join

/-- Update live facts after an atomic transition. A departing attacker keeps the
last observed value. Seed missing entries from the prior position for arbitrary
combat snapshots. Inner observations survive an enclosing resolution. -/
def State.observeDefendingPlayers (prior next : State α) : List (Ref × Option Player) := Id.run do
  let mut facts := next.lastDefendingPlayers
  let attacking := next.attackingCreatures
  for r in prior.attackingCreatures do
    if !attacking.contains r && (facts.lookup r).isNone then
      facts := (r, prior.defendingPlayerFor? r) :: facts
  if attacking.isEmpty then return facts
  let b := next.board
  for r in attacking do
    let p := (defendingTarget next b r).bind (Target.defendingPlayer? b)
    if facts.lookup r != some p then facts := (r,p) :: facts.filter (·.1 != r)
  return facts

/-- CR 508.6 counts only attacks directed at the named player. -/
def State.isAttackingPlayer (s : State α) (p defender : Player) : Bool :=
  let b := s.board
  s.active == p && s.attackingCreatures.any fun r => defendingTarget s b r == some (.player defender)

/-- An omitted turn queries the whole game. The player is the one who actually
declared the attack, regardless of who now controls the creature. -/
def State.hasAttackedPlayer (s : State α) (p defender : Player) (turn : Option Nat := none) : Bool :=
  s.attackHistory.any fun d =>
    d.player == p && turn.all (· == d.turn) && d.attacks.any (·.defender == .player defender)

/-- CR 506.6. Only declarations directed at the named player count, even
when other attackers were declared against that player's permanents. -/
def DeclaredAttacks.attacksPlayerAlone (declaration : DeclaredAttacks) (attacker : Ref) (defender : Player) : Bool :=
  (declaration.attacks.filter (·.defender == .player defender)).map Attack.attacker == [attacker]

/-- CR 506.7. Consult the requirements at declaration, which are independent
of whether a different legal declaration was available. -/
def DeclaredAttacks.hadToAttack (declaration : DeclaredAttacks) (creature : Ref) : Bool :=
  declaration.required.contains creature

/-- CR 506.6. Count current assignments, including creatures that entered
attacking or were redirected since the original declaration. -/
def State.isAttackingPlayerAlone (s : State α) (attacker : Ref) (defender : Player) : Bool :=
  let board := s.board
  s.attackingCreatures.filter (fun r => defendingTarget s board r == some (.player defender)) == [attacker]

end Qedh
