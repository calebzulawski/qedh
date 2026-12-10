import Qedh.Rules.CR506Combat
import Qedh.Rules.CR801Influence

namespace Qedh

/-- CR 508.7b/c. The attacker must still participate. Its controller determines
the eligible defenders even when an opponent makes the choice. -/
def State.reselectionOptions (s : State α) (creatures : List Ref) : List (Ref × List Target) :=
  let b := s.board
  creatures.map fun r => (r, Id.run do
    if !s.attackingCreatures.contains r then return []
    let some o := combatant b s.active r | return []
    let some controller := o.values.controller | return []
    return (duelSeating.reselectionSeats controller).flatMap b.destinationsDefendedBy)

/-- CR 508.7a. Change only the current destination. Reselecting a permanent
that previously left combat permits a fresh attack on it if it is eligible again. -/
def CombatState.withDefender (c : CombatState) (r : Ref) (target : Target) : CombatState :=
  let other := c.attackedPermanents.filter (·.attacker != r)
  match target with
  | .ability _ => c
  | .player _ => {c with attackedPermanents := other}
  | .object d =>
    let fresh : PermanentAttack := ⟨r,d,false⟩
    if c.attackedPermanents.any (·.attacker == r) then
      {c with attackedPermanents := c.attackedPermanents.map fun a => if a.attacker == r then fresh else a}
    else {c with attackedPermanents := c.attackedPermanents ++ [fresh]}

theorem CombatState.withDefender_participation (c : CombatState) (r : Ref) (t : Target) :
    (c.withDefender r t).attackingCreatures = c.attackingCreatures ∧
    (c.withDefender r t).blocks = c.blocks ∧
    (c.withDefender r t).blockedByEffects = c.blockedByEffects := by
  cases t <;> simp [withDefender,attackingCreatures,originalAttackers] <;> split <;> simp

/-- CR 506.3g, 508.4b/c. Join the current attack without declaring an attacker.
A fresh role cannot revive old blocking relationships after removal from combat.
A creature already attacking keeps its current blocked or unblocked status. -/
def State.assignAttack? (s : State α) (r : Ref) (target : Target) : Option (State α) := do
  guard ((s.entryAttackOptions s.board r (.specified (some target))).contains target)
  let c := s.toCombatState.withDefender r target
  if s.attackingCreatures.contains r then return {s with toCombatState := c}
  let fresh := if c.blocks.any (·.attacker == r) then c.markUnblocked [r]
    else {c with blockedByEffects := c.blockedByEffects.erase r, unblockedByEffects := c.unblockedByEffects.erase r}
  return {s with toCombatState := {fresh with assignedAttackers := fresh.assignedAttackers ++ [r]}}

theorem State.assignAttack_iff (s : State α) (r : Ref) (t : Target) :
    (s.assignAttack? r t).isSome = true ↔
      s.step.phase = .combat ∧ (combatant s.board s.active r).isSome = true ∧
        legalDefender s.board s.active t = true := by
  have options := s.specified_entry_defender_iff s.board r (some t) t
  simp only [true_and, eq_self] at options
  rw [← options]
  by_cases mem : t ∈ s.entryAttackOptions s.board r (.specified (some t))
  · simp [assignAttack?, mem, guard]
    split <;> rfl
  · simp [assignAttack?, mem, guard]

/-- CR 508.4. Making a creature attack leaves its card in place, preserves the
attack declaration history, and queues no attack triggers. -/
theorem State.assignAttack_preserves_history (s next : State α) (r : Ref) (t : Target)
    (accepted : s.assignAttack? r t = some next) :
    next.cards = s.cards ∧ next.attackHistory = s.attackHistory ∧ next.waiting = s.waiting := by
  by_cases mem : t ∈ s.entryAttackOptions s.board r (.specified (some t))
  · simp [assignAttack?, mem, guard] at accepted
    split at accepted <;> cases accepted <;> exact ⟨rfl,rfl,rfl⟩
  · have ok := (s.assignAttack_iff r t).mp (by rw [accepted]; rfl)
    exact (mem ((s.specified_entry_defender_iff s.board r (some t) t).mpr
      ⟨ok.1,ok.2.1,rfl,ok.2.2⟩)).elim

/-- Each supplied answer is for a distinct participating creature and a legal
defender. A mandatory instruction also requires an answer for every creature. -/
abbrev LegalReselection (options : List (Ref × List Target)) (optional : Bool) (answers : List Attack) : Prop :=
  (answers.map Attack.attacker).Nodup ∧
  (∀ a ∈ answers, (options.lookup a.attacker).any (·.contains a.defender) = true) ∧
  (optional = true ∨ ∀ row ∈ options, row.1 ∈ answers.map Attack.attacker)

/-- Answers may arrive in any order. Applying them in prompt order preserves
the same state representation for every ordering of one selection. -/
def State.reselectDefenders? (s : State α) (creatures : List Ref) (answers : List Attack)
    (optional := false) : Option (State α) :=
  if LegalReselection (s.reselectionOptions creatures) optional answers then
    let combat := creatures.foldl (init := s.toCombatState) fun c r =>
      match answers.find? (·.attacker == r) with
      | some a => c.withDefender r a.defender
      | none => c
    some {s with toCombatState := combat}
  else none

theorem State.reselectDefenders_iff (s : State α) (creatures : List Ref) (answers : List Attack) (optional : Bool) :
    (s.reselectDefenders? creatures answers optional).isSome = true ↔
      LegalReselection (s.reselectionOptions creatures) optional answers := by
  unfold reselectDefenders?
  split
  · rename_i legal
    exact iff_of_true rfl legal
  · rename_i illegal
    exact iff_of_false (by simp) illegal

theorem State.reselection_preserves_declaration (s t : State α) (creatures : List Ref) (answers : List Attack)
    (optional : Bool) (accepted : s.reselectDefenders? creatures answers optional = some t) :
    t.attackHistory = s.attackHistory ∧ t.waiting = s.waiting ∧ t.cards = s.cards := by
  unfold reselectDefenders? at accepted
  split at accepted
  · cases accepted
    exact ⟨rfl,rfl,rfl⟩
  · contradiction

end Qedh
