import Qedh.Rules.CR603Events
import Qedh.Rules.CR701Goad

namespace Qedh

/-- A row contains the assignments available to one participant. A declaration
can omit that participant or use one assignment. Rows fix a canonical order
only for searching alternatives. Players can propose assignments in any order. -/
def combatSelections : List (List β) → List (List β)
  | [] => [[]]
  | row :: rows =>
    let rest := combatSelections rows
    rest ++ row.flatMap (fun x => rest.map (x :: ·))

/-- Any declaration assigning each participant at most once has a canonical
representative whenever its assignments occur in those participants' rows. -/
theorem combatSelections_complete [DecidableEq β] (key : β → κ) (options : κ → List β)
    (participants : List κ) (chosen : List β) (distinct : (chosen.map key).Nodup)
    (available : ∀ x ∈ chosen, key x ∈ participants ∧ x ∈ options (key x)) :
    ∃ d ∈ combatSelections (participants.map options), d.Perm chosen := by
  induction participants generalizing chosen with
  | nil =>
    cases chosen with
    | nil => exact ⟨[], by simp [combatSelections], .refl _⟩
    | cons x xs => simpa using (available x (by simp)).1
  | cons p ps ih =>
    by_cases uses : ∃ x ∈ chosen, key x = p
    · obtain ⟨x, hx, rfl⟩ := uses
      have reorder := List.perm_cons_erase hx
      have uniq := (reorder.map key).nodup distinct
      simp only [List.map_cons, List.nodup_cons] at uniq
      obtain ⟨d, hd, perm⟩ := ih (chosen.erase x) uniq.2 (by
        intro y hy
        obtain ⟨mem, opt⟩ := available y (List.mem_of_mem_erase hy)
        refine ⟨(List.mem_cons.mp mem).resolve_left (fun eq => uniq.1 ?_), opt⟩
        exact eq ▸ List.mem_map_of_mem hy)
      refine ⟨x :: d, ?_, (perm.cons x).trans reorder.symm⟩
      simp only [List.map_cons, combatSelections, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨x,(available x hx).2,d,hd,rfl⟩
    · obtain ⟨d, hd, perm⟩ := ih chosen distinct (by
        intro y hy
        obtain ⟨mem, opt⟩ := available y hy
        exact ⟨(List.mem_cons.mp mem).resolve_left (fun eq => uses ⟨y,hy,eq⟩),opt⟩)
      exact ⟨d, List.mem_append_left _ hd, perm⟩

/-- Search the same domain without allocating the Cartesian product. -/
def findCombatSelection? (accept : List β → Bool) : List (List β) → Option (List β)
  | [] => if accept [] then some [] else none
  | row :: rows =>
    (findCombatSelection? accept rows).orElse fun _ => row.findSome? fun x =>
      (findCombatSelection? (fun tail => accept (x :: tail)) rows).map (x :: ·)

theorem findCombatSelection_none_iff (rows : List (List β)) (accept : List β → Bool) :
    findCombatSelection? accept rows = none ↔ ∀ d ∈ combatSelections rows, accept d = false := by
  induction rows generalizing accept with
  | nil => simp [combatSelections, findCombatSelection?]
  | cons row rows ih =>
    simp [combatSelections, findCombatSelection?, ih]
    grind

/-- Each group is one requirement. Any one assignment within the group
satisfies it. Two occurrences of a printed requirement count independently. -/
def combatScore [DecidableEq β] (groups : List (List β)) (chosen : List β) :=
  groups.countP fun alternatives => alternatives.any chosen.contains

theorem combatScore_perm [DecidableEq β] (groups : List (List β)) {xs ys : List β} (same : xs.Perm ys) :
    combatScore groups xs = combatScore groups ys := by
  have contains_eq : (xs.contains : β → Bool) = ys.contains := funext fun _ => same.contains_eq
  simp [combatScore, contains_eq]

/-- CR 508.1d, 509.1c. Subject to restrictions, no declaration may satisfy
more requirements. Reaching the upper bound avoids searching any alternatives. -/
def maximizesCombat [DecidableEq β] (rows groups : List (List β)) (feasible : List β → Bool)
    (chosen : List β) : Bool :=
  let n := combatScore groups chosen
  n == groups.countP (fun alternatives => !alternatives.isEmpty) ||
    (findCombatSelection? (fun other => feasible other && decide (n < combatScore groups other)) rows).isNone

theorem maximizesCombat_iff [DecidableEq β] (rows groups : List (List β)) (feasible : List β → Bool)
    (chosen : List β) :
    maximizesCombat rows groups feasible chosen = true ↔
      ∀ other ∈ combatSelections rows, feasible other = true → combatScore groups other ≤ combatScore groups chosen := by
  have bound (d : List β) : combatScore groups d ≤ groups.countP (fun alternatives => !alternatives.isEmpty) := by
    apply List.countP_mono_left
    intro alternatives _ satisfied
    cases alternatives <;> simp_all
  simp only [maximizesCombat, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    findCombatSelection_none_iff, Bool.and_eq_false_imp, decide_eq_false_iff_not, Nat.not_lt]
  constructor
  · rintro (full | maximum)
    · intro d _ _
      simpa only [full] using bound d
    · exact maximum
  · exact Or.inr

/-- Used when a policy would decline a declaration, but that would violate a
requirement. An ambiguity is returned to the player as a choice. -/
def uniqueCombatSelection? [DecidableEq β] (rows : List (List β)) (legal : List β → Bool) : Option (List β) := do
  let first ← findCombatSelection? legal rows
  guard (findCombatSelection? (fun other => other != first && legal other) rows).isNone
  return first

structure CombatDemand where
  source : Ref
  controller : Player
  rule : CombatRequirement
  deriving DecidableEq, Repr

def Object.combatTextActive (o : Object α) :=
  o.zone.kind == o.values.face.abilityZone o.card.kind

def Board.combatRequirements (b : Board α) : List CombatDemand :=
  b.flatMap fun o =>
    let printed := if !o.combatTextActive then [] else o.values.face.abilities.filterMap fun
      | .combatRequirement req => some (⟨o.ref, o.controllerOrOwner, req⟩ : CombatDemand)
      | _ => none
    if o.zone != .battlefield then printed else printed ++ o.card.combatEffects.flatMap fun e =>
      let (controller, rules) := e.requirements
      rules.map (⟨o.ref,controller,·⟩)

def Board.combatLimit (b : Board α) (limit : CombatRestriction → Option Nat) (count : Nat) : Bool :=
  b.all fun o => !o.combatTextActive || o.values.face.abilities.all fun
    | .combatRestriction rule => (limit rule).all (count ≤ ·)
    | _ => true

def CombatDemand.matchesCombatant (d : CombatDemand) (board : Board α) (which : DamageObjectMatch) (r : Ref) :=
  which.accepts board d.source d.controller r (board.lookup r)

end Qedh
