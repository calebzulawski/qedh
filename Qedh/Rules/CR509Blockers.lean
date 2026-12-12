import Qedh.Rules.CR508Attackers
import Qedh.Rules.CR603Events

namespace Qedh

/-- Landwalk consults the defending player's lands even when the attack is
directed at a planeswalker. Only the declaration of a blocker uses evasion. -/
def Object.hasLandwalkAgainst (attacker : Object α) (board : Board α) (defender : Player) : Bool :=
  attacker.values.face.keywords.any fun
    | .landwalk quality => board.any fun o => o.zone == .battlefield && o.values.controller == some defender &&
        o.values.face.types.contains .land && quality.matchesFace o.values.face
    | _ => false

/-- A third permanent can restrict which creatures may block. Both selectors
are relative to the source of that restriction. -/
def Board.permitsBlockPair (board : Board α) (attacker blocker : Object α) : Bool :=
  board.all fun src => !src.combatTextActive || src.values.face.abilities.all fun
    | .combatRestriction (.forbidBlocks blockers attackers) =>
      !(blockers.accepts board src.ref src.controllerOrOwner blocker.ref (some blocker) &&
        attackers.accepts board src.ref src.controllerOrOwner attacker.ref (some attacker))
    | _ => true

/-- CR 509.1a/b and 702.9. Multiple creatures may block the same attacker. -/
def canBlock (s : State α) (b : Board α) (pair : Block) : Bool :=
  (combatant b s.active pair.attacker).any fun a =>
  (combatant b s.active.opponent pair.blocker).any fun d =>
    s.attackingCreatures.contains pair.attacker && !d.card.tapped &&
    (a.values.face.abilities.all fun
      | .combatRestriction .cannotBeBlocked => false
      | .combatRestriction (.cannotBeBlockedBy f) => !f.matches b d
      | _ => true) &&
    b.permitsBlockPair a d && !a.hasLandwalkAgainst b s.active.opponent && !a.protectedFrom d &&
    (a.values.face.keywords.contains .shadow == d.values.face.keywords.contains .shadow) &&
    (d.values.face.abilities.all fun
      | .combatRestriction (.cannotBlock f) => !f.matches b a
      | _ => true) &&
    (!a.values.face.keywords.contains .flying || d.values.face.keywords.contains .flying ||
      d.values.face.keywords.contains .reach)

/-- CR 702.111b. A menace creature may be left unblocked. Two different
blockers must be assigned to that creature if it is blocked. -/
def menaceSatisfied (b : Board α) (pairs : List Block) : Bool :=
  pairs.all fun pair =>
    !(b.lookup pair.attacker).any (·.values.face.keywords.contains .menace) ||
      pairs.any (fun other => other.attacker == pair.attacker && other.blocker != pair.blocker)

/-- CR 509.1a. Absence of a finite upper bound means any number. Read the
derived abilities once for this creature, including separate grants. -/
def Face.blockCapacity (f : Face α) : Option Nat :=
  f.abilities.foldl (init := some 1) fun capacity ability => match ability with
    | .blockAllowance .anyNumber => none
    | .blockAllowance (.additional n) => capacity.map (· + n)
    | _ => capacity

private def capacityOf (b : Board α) (r : Ref) : Option Nat :=
  (b.lookup r).elim (some 1) (·.values.face.blockCapacity)

/-- An ordinary blocker has one choice across all attackers. A creature
that can block several has one independent choice per distinct attacker. -/
def blockChoiceKey (b : Board α) (pair : Block) : Ref × Option Ref :=
  (pair.blocker, if capacityOf b pair.blocker == some 1 then none else some pair.attacker)

private def defendingCreatures (s : State α) (b : Board α) :=
  (b.filter (fun o => o.zone == .battlefield && o.values.controller == some s.active.opponent &&
    o.values.face.types.contains .creature)).map Object.ref

/-- Restrictions specifying a number of blocking creatures count participants.
A creature blocking two attackers still contributes one. -/
def blockerCount (s : State α) (b : Board α) (pairs : List Block) :=
  (defendingCreatures s b).eraseDups.countP fun r => pairs.any (·.blocker == r)

abbrev BlockRestrictions (s : State α) (b : Board α) (bs : List Block) : Prop :=
  (bs.map (blockChoiceKey b)).Nodup ∧ bs.all (canBlock s b) = true ∧ menaceSatisfied b bs = true ∧
  b.combatLimit (fun | .maximumBlockers n => some n | _ => none) (blockerCount s b bs) = true ∧
  bs.all (fun pair => (capacityOf b pair.blocker).all (bs.countP (·.blocker == pair.blocker) ≤ ·) &&
    (b.lookup pair.blocker).any fun o => o.values.face.abilities.all fun
      | .combatRestriction (.minimumBlockers n) => blockerCount s b bs ≥ n
      | _ => true) = true

private def eligibleBlocks (s : State α) (b : Board α) :=
  (defendingCreatures s b).flatMap fun blocker =>
    (s.attackingCreatures.map (fun r => (⟨blocker,r⟩ : Block))).filter (canBlock s b)

def blockOptions (s : State α) (b : Board α) : List (List Block) :=
  let pairs := eligibleBlocks s b
  let key := blockChoiceKey b
  (pairs.map key).eraseDups.map fun k => pairs.filter (fun pair => key pair == k)

theorem feasible_blocks_represented {s : State α} (h : BlockRestrictions s b pairs) :
    ∃ d ∈ combatSelections (blockOptions s b), d.Perm pairs := by
  apply combatSelections_complete (blockChoiceKey b) _ _ _ h.1
  intro pair member
  have can := List.all_eq_true.mp h.2.1 pair member
  obtain ⟨_,_,ok⟩ := (Option.any_eq_true _ _).mp can
  obtain ⟨o,found,pass⟩ := (Option.any_eq_true _ _).mp ok
  obtain ⟨onBoard,refEq,onField,ctrl,creature⟩ := combatant_on_field found
  have attacks : pair.attacker ∈ s.attackingCreatures := by
    simp only [Bool.and_eq_true, List.contains_iff_mem] at pass
    grind
  have eligible : pair ∈ eligibleBlocks s b := by
    apply List.mem_flatMap.mpr
    refine ⟨o.ref,List.mem_map_of_mem (List.mem_filter.mpr ⟨onBoard,by simp [onField,ctrl,List.contains_iff_mem.mp creature]⟩),?_⟩
    rw [refEq]
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨pair.attacker,attacks,rfl⟩,can⟩
  exact ⟨(mem_eraseDups (blockChoiceKey b pair) _).mpr (List.mem_map_of_mem eligible),
    List.mem_filter.mpr ⟨eligible,by simp⟩⟩

def blockRequirements (s : State α) (b : Board α) (rows : List (List Block))
    (rules : List CombatDemand) :=
  rules.flatMap fun source => match source.rule with
    | .block blockers attacker =>
      ((defendingCreatures s b).eraseDups.filter (source.matchesCombatant b blockers)).map fun r =>
        rows.flatten.filter fun pair => pair.blocker == r && source.matchesCombatant b attacker pair.attacker
    | .beBlocked attackers blocker =>
      (s.attackingCreatures.filter (source.matchesCombatant b attackers)).map fun r =>
        rows.flatten.filter fun pair => pair.attacker == r && source.matchesCombatant b blocker pair.blocker
    | .attack .. => []

def blockRequirementsMet (s : State α) (b : Board α) (pairs : List Block) : Bool :=
  let rules := b.combatRequirements
  if !rules.any (fun d => match d.rule with | .attack .. => false | _ => true) then true else
    let rows := blockOptions s b
    let elected := electedCharges (blockCharges b b.combatCostSources) pairs
    maximizesCombat rows (blockRequirements s b rows rules)
      (fun d => decide (BlockRestrictions s b d ∧ d.all elected = true)) pairs

abbrev BlockersOK (s : State α) (b : Board α) (bs : List Block) : Prop :=
  BlockRestrictions s b bs ∧ blockRequirementsMet s b bs = true

/-- CR 509.1g–i, 509.3a–g. Classify the whole declaration simultaneously.
Each participant appears once in a role event and each relationship has its
own pair events. Entering attackers are included in the supplied combatants. -/
def blockDeclarationEvents (attackers : List (Ref × Option Target)) (pairs : List Block) : List BlockEvent :=
  let blockers := (pairs.map Block.blocker).eraseDups
  let roles := attackers.map fun (r, defender) =>
    if pairs.any (·.attacker == r) then BlockEvent.becomesBlocked r else .attacksUnblocked r defender
  blockers.map .blocks ++ roles ++ pairs.flatMap fun pair => [.blocksCreature pair, .blockedByCreature pair]

theorem unblocked_event_iff (attackers : List (Ref × Option Target)) (pairs : List Block) (r : Ref)
    (target : Option Target) :
    .attacksUnblocked r target ∈ blockDeclarationEvents attackers pairs ↔
      (r,target) ∈ attackers ∧ pairs.any (·.attacker == r) = false := by
  simp only [blockDeclarationEvents, List.mem_append, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ((⟨_,_,h⟩ | ⟨a,member,h⟩) | ⟨_,_,h⟩)
    · cases h
    · rcases a with ⟨attacker,defender⟩
      split at h
      · cases h
      · cases h
        simp_all
    · simp at h
  · rintro ⟨member,unblocked⟩
    exact Or.inl (Or.inr ⟨(r,target),member,by simp [unblocked]⟩)

/-- CR 603.2e, 509.3c. A prior effect may already have given the attacker
blocked status. A subsequent declaration still records who blocked whom. -/
def CombatState.declarationEvents (prior : CombatState) (attackers : List (Ref × Option Target))
    (pairs : List Block) : List BlockEvent :=
  (blockDeclarationEvents attackers pairs).filter fun
    | .becomesBlocked r => !prior.wasBlocked r
    | _ => true

theorem CombatState.declaration_does_not_retrigger (c : CombatState) (r : Ref)
    (already : c.wasBlocked r = true) (attackers : List (Ref × Option Target)) (pairs : List Block) :
    .becomesBlocked r ∉ c.declarationEvents attackers pairs := by
  simp [declarationEvents, already]

/-- CR 509.1–2a. Record every occurrence against the same board before the
active player's priority checkpoint. -/
def declareBlockers [DecidableEq α] (book : Rulebook α) (s : State α) (pairs : List Block) : State α :=
  let board := s.board
  let attackers := s.attackingCreatures.map fun r => (r, defendingTarget s board r)
  let declared := {s with
    blocks := pairs, assignedBlocks := s.blockPairsAfterDeclarationOrEntry pairs
    blockedByEffects := [], unblockedByEffects := [], window := .priority s.active}
  recordEventBatchOn book board declared ((s.declarationEvents attackers pairs).map GameEvent.blocking)

/-- CR 509.1h, 509.3c/d. Becoming blocked by an effect doesn't assign a
blocking creature. Only a previously unblocked attacker triggers. -/
def State.becomeBlocked [DecidableEq α] (s : State α) (book : Rulebook α) (r : Ref) : State α :=
  let mark := {s with toCombatState := s.markBlocked [r]}
  match s.blockStatus? r with
  | some .unblocked => recordEvent book mark (.blocking (.becomesBlocked r))
  | some .undetermined => mark
  | _ => s

theorem State.becomeBlocked_preserves_pairs [DecidableEq α] (s : State α) (book : Rulebook α) (r : Ref) :
    (s.becomeBlocked book r).blocks = s.blocks := by
  unfold becomeBlocked
  split <;> rfl

end Qedh
