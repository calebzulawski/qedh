import Qedh.Rules.CR509Blockers
import Qedh.Rules.CR120Damage

namespace Qedh

def Object.combatPower (o : Object α) : Nat :=
  (o.creatureStats.map Stats.power).getD 0 |>.toNat

def assignedTo (hits : List Hit) (t : Target) : Nat :=
  ((hits.filter (·.target == t)).map Hit.amount).sum

/-- CR 510.4. Remember the participants' abilities at the beginning of the
first step even if a creature assigns zero damage or its abilities change. -/
def firstStrikeGroup (s : State α) : List Ref :=
  let b := s.board
  (s.attackingCreatures.filterMap (combatant b s.active) ++
    s.blockingCreatures.filterMap (combatant b s.active.opponent)).filterMap fun o =>
    if o.values.face.keywords.any (fun k => k == .firstStrike || k == .doubleStrike) then some o.ref else none

def assignsThisStep (s : State α) (o : Object α) : Bool :=
  if s.step == .firstDamage then s.firstStrikers.contains o.ref
  else !s.firstStrikers.contains o.ref || o.values.face.keywords.contains .doubleStrike

/-- CR 509.1h, 510.1b/c. The attacker's blocked status determines whether
it may assign damage to creatures. A pre-declaration entrant can still
be blocking an attacker later declared unblocked. -/
def CombatState.blockersForDamage (c : CombatState) (attacker : Ref) : List Block :=
  if c.wasBlocked attacker then c.currentBlocks.filter (·.attacker == attacker) else []

/-- CR 510.1 and 702.19. An attacker remains blocked when its last blocker
leaves. The active player supplies the distribution among multiple blockers. -/
def attackerDamageOK (s : State α) (b : Board α) (r : Ref) (allHits : List Hit) : Bool := Id.run do
  let hits := allHits.filter (·.source == r)
  let some a := combatant b s.active r | return hits.isEmpty
  if !assignsThisStep s a then return hits.isEmpty
  let pairs := s.blockersForDamage r
  let blockers := pairs.filterMap fun pair => combatant b s.active.opponent pair.blocker
  let defender := defendingTarget s b r
  let trample := a.values.face.keywords.contains .trample
  let canHitDefender := defender.isSome && (!s.wasBlocked r || trample)
  let wanted := if canHitDefender || !blockers.isEmpty then a.combatPower else 0
  return (hits.map Hit.amount).sum == wanted &&
    hits.all (fun h => h.amount > 0 && ((canHitDefender && some h.target == defender) ||
      blockers.any (fun d => h.target == .object d.ref))) &&
    (!s.wasBlocked r || defender.all (fun t => assignedTo hits t == 0) || blockers.all fun d =>
      let deadly := allHits.any fun h => h.target == .object d.ref && h.amount > 0 &&
        (b.lookup h.source).any (·.values.face.keywords.contains .deathtouch)
      (d.creatureDamageThreshold? deadly).getD 0 ≤ assignedTo allHits (.object d.ref))

abbrev DamageOK (s : State α) (b : Board α) (hits : List Hit) : Prop :=
  hits.all (fun h => s.attackingCreatures.contains h.source) = true ∧
  s.attackingCreatures.all (fun r => attackerDamageOK s b r hits) = true

/-- CR 510.1d. A blocking creature can assign damage only to attackers it
still blocks as this damage step begins. -/
def blockedAttackers (s : State α) (b : Board α) (r : Ref) : List Ref :=
  (s.currentBlocks.filter (·.blocker == r)).filterMap fun pair =>
    (combatant b s.active pair.attacker).map Object.ref

def blockerDamageOK (s : State α) (b : Board α) (r : Ref) (allHits : List Hit) : Bool := Id.run do
  let hits := allHits.filter (·.source == r)
  let some o := combatant b s.active.opponent r | return hits.isEmpty
  let targets := blockedAttackers s b r
  if !assignsThisStep s o || targets.isEmpty then return hits.isEmpty
  return (hits.map Hit.amount).sum == o.combatPower && hits.all fun h =>
    h.amount > 0 && targets.any (fun t => h.target == .object t)

abbrev BlockerDamageOK (s : State α) (b : Board α) (hits : List Hit) : Prop :=
  hits.all (fun h => s.blockingCreatures.contains h.source) = true ∧
  s.blockingCreatures.all (fun r => blockerDamageOK s b r hits) = true

/-- Assigning one blocker to any number of attackers spends its power once. -/
theorem blocker_assigns_power {s : State α} (h : BlockerDamageOK s b hits)
    (blocks : r ∈ s.blockingCreatures) (live : combatant b s.active.opponent r = some o)
    (now : assignsThisStep s o = true) (targets : (blockedAttackers s b r).isEmpty = false) :
    ((hits.filter (·.source == r)).map Hit.amount).sum = o.combatPower := by
  have valid := List.all_eq_true.mp h.2 r blocks
  simp [blockerDamageOK, live, now, targets] at valid
  exact valid.1

def acceptsCombatDamage (s : State α) (b : Board α) (p : Player) (hits : List Hit) : Bool :=
  match s.window with
  | .turnAction => p == s.active && decide (DamageOK s b hits)
  | .assignBlockerDamage announced => p == s.active.opponent && decide (DamageOK s b announced) &&
      decide (BlockerDamageOK s b hits)
  | _ => false

def forcedBlockerDamage? (s : State α) (b : Board α) : Option (List Hit) := do
  let groups ← s.blockingCreatures.mapM fun r => do
    let some o := combatant b s.active.opponent r | return []
    if !assignsThisStep s o || o.combatPower == 0 then return []
    match blockedAttackers s b r with
    | [] => return []
    | [t] => return [⟨r, .object t, o.combatPower⟩]
    | _ => none
  return groups.flatten

/-- CR 510.2–3. Both declarations are complete before any damage is dealt. -/
private def dealAssignedCombat [DecidableEq α] (book : Rulebook α) (s : State α)
    (assignments : List Hit) : State α :=
  let b := s.board
  let pairs := (assignments.map fun h => (h.source, h.target)).eraseDups
  let next := dealDamage book s (pairs.map fun (src, dst) =>
    ⟨src, b.lookup src, dst, assignedTo (assignments.filter (·.source == src)) dst, true⟩)
  {next with window := .priority s.active}

/-- CR 510.1. A forced defending assignment can finish in the same move.
Otherwise the active player's announcement remains inspectable until the reply. -/
def dealCombat [DecidableEq α] (s : State α) (hits : List Hit) (book : Rulebook α := .empty) : State α :=
  match s.window with
  | .assignBlockerDamage announced => dealAssignedCombat book s (announced ++ hits)
  | _ => match forcedBlockerDamage? s s.board with
    | some replies => dealAssignedCombat book s (hits ++ replies)
    | none => {s with window := .assignBlockerDamage hits}

theorem dealCombat_waits [DecidableEq α] (book : Rulebook α) (s : State α) (hits : List Hit)
    (first : s.window = .turnAction) (choice : forcedBlockerDamage? s s.board = none) :
    dealCombat s hits book = {s with window := .assignBlockerDamage hits} := by
  simp [dealCombat, first, choice]

/-- Supply an assignment only when the attacker has at most one possible
recipient. Trample and multiple live blockers can require an explicit choice. -/
def forcedAttackerDamage? (s : State α) : Option (List Hit) := do
  let b := s.board
  let groups ← s.attackingCreatures.mapM fun r => do
    let some o := combatant b s.active r | return []
    if !assignsThisStep s o || o.combatPower == 0 then return []
    let pairs := s.blockersForDamage r
    let live := pairs.filterMap (fun pair => combatant b s.active.opponent pair.blocker)
    let defender := defendingTarget s b r
    let trample := o.values.face.keywords.contains .trample
    match live with
    | [] => return if !s.wasBlocked r || trample then defender.toList.map (fun t => ⟨r, t, o.combatPower⟩) else []
    | [d] =>
      let lethal := (d.creatureDamageThreshold? (o.values.face.keywords.contains .deathtouch)).getD 0
      let shared := s.currentBlocks.any fun pair => pair.blocker == d.ref && pair.attacker != r
      guard (!trample || defender.isNone || (!shared && o.combatPower ≤ lethal))
      return [⟨r, .object d.ref, o.combatPower⟩]
    | _ => none
  return groups.flatten

def forcedDamage? (s : State α) : Option (List Hit) :=
  match s.window with
  | .assignBlockerDamage _ => forcedBlockerDamage? s s.board
  | _ => forcedAttackerDamage? s

end Qedh
