import Qedh.Rules.CR506Declarations

namespace Qedh

structure CombatCostSource where
  source : Ref
  ability : Nat
  controller : Player
  rule : CombatCostRule
  deriving DecidableEq, Repr

structure CombatCharge where
  source : Ref
  ability : Nat
  creature : Ref
  againstAttacker : Option Ref
  price : ResourceCost
  deriving DecidableEq, Repr

def Board.combatCostSources (b : Board α) : List CombatCostSource :=
  b.flatMap fun o => if !o.combatTextActive then [] else
    o.values.face.abilities.zipIdx.filterMap fun (a, i) => do
      let .combatCost rule := a | none
      guard (rule.whileSource.matches b o)
      return ⟨o.ref, i, o.controllerOrOwner, rule⟩

def attackCharges (b : Board α) (sources : List CombatCostSource) (a : Attack) : List CombatCharge :=
  sources.filterMap fun src => do
    let .attack who defender := src.rule.scope | none
    guard (who.accepts b src.source src.controller a.attacker (b.lookup a.attacker) &&
      defender.accepts b src.source src.controller a.defender)
    return ⟨src.source, src.ability, a.attacker, none, src.rule.price⟩

def blockCharges (b : Board α) (sources : List CombatCostSource) (pair : Block) : List CombatCharge :=
  sources.filterMap fun src => do
    let accepts := fun (who : DamageObjectMatch) r => who.accepts b src.source src.controller r (b.lookup r)
    let againstAttacker ← match src.rule.scope with
      | .block who => do guard (accepts who pair.blocker); pure none
      | .blockAgainst who attacker => do
        guard (accepts who pair.blocker && accepts attacker pair.attacker)
        pure (some pair.attacker)
      | .attack .. => none
    return ⟨src.source, src.ability, pair.blocker, againstAttacker, src.rule.price⟩

/-- A rival declaration cannot force the player to incur a cost they declined.
Source and ability distinguish cumulative costs. The creature (and, for a
per-pair block cost, the attacker) distinguishes uses of a single ability. -/
def electedCharges (price : β → List CombatCharge) (chosen : List β) : β → Bool :=
  let accepted := chosen.flatMap price
  fun x => (price x).all accepted.contains

theorem electedCharges_iff (price : β → List CombatCharge) (chosen : List β) (x : β) :
    electedCharges price chosen x = true ↔ ∀ charge ∈ price x, ∃ y ∈ chosen, charge ∈ price y := by
  simp [electedCharges, List.all_eq_true, List.mem_flatMap]

inductive CombatDeclaration
  | attackers (attacks : List Attack)
  | blockers (pairs : List Block)
  deriving DecidableEq, Repr

def CombatDeclaration.charges (b : Board α) (d : CombatDeclaration) : List CombatCharge :=
  let sources := b.combatCostSources
  match d with
  | .attackers [] | .blockers [] => []
  | .attackers attacks => (attacks.flatMap (attackCharges b sources)).eraseDups
  | .blockers pairs => (pairs.flatMap (blockCharges b sources)).eraseDups

structure PreparedCombat (α : Type) where
  position : State α
  charges : List CombatCharge
  deriving DecidableEq, Repr

def PreparedCombat.total (prepared : PreparedCombat α) : ResourceCost :=
  prepared.charges.foldl (fun acc charge => acc.plus charge.price) {}

/-- CR 702.20b. Read vigilance from the derived face at the tap step. -/
def Face.tapsToAttack (f : Face α) : Bool := !f.keywords.contains .vigilance

theorem Face.vigilance_prevents_attack_tap (f : Face α) (h : .vigilance ∈ f.keywords) :
    f.tapsToAttack = false := by simp [tapsToAttack, h]

/-- CR 702.20c. Inserting vigilance anywhere on an already vigilant face
preserves its attack tap decision, with arbitrary other abilities. -/
theorem Face.vigilance_redundant (f : Face α) (pre post : List (Ability α))
    (already : .vigilance ∈ ({f with abilities := pre ++ post} : Face α).keywords) :
    ({f with abilities := pre ++ [.keyword .vigilance] ++ post} : Face α).tapsToAttack =
      ({f with abilities := pre ++ post} : Face α).tapsToAttack := by
  rw [Face.vigilance_prevents_attack_tap _ already]
  apply Face.vigilance_prevents_attack_tap
  simp [Face.keywords]

/-- CR 508.1f precedes 508.1h. Blockers stay untapped during preparation. -/
def CombatDeclaration.reserve (d : CombatDeclaration) (s : State α) : State α :=
  match d with
  | .attackers attacks => if attacks.isEmpty then s else
    let rs := attacks.map Attack.attacker
    {s with cards := s.mapObjects fun o =>
      if rs.contains o.ref && o.values.face.tapsToAttack then {o.card with tapped := true}
      else o.card}
  | _ => s

def CombatDeclaration.prepare (d : CombatDeclaration) (s : State α) : PreparedCombat α :=
  match d with
  | .attackers [] | .blockers [] => ⟨s, []⟩
  | _ =>
    let reserved := d.reserve s
    ⟨reserved, d.charges reserved.board⟩

/-- As a whole declaration taps, cost-granting abilities and their conditions
may change. Compare the charges each rival would actually incur. -/
def usesElectedAttackCosts (s : State α) (elected : List CombatCharge) (rival : List Attack) : Bool :=
  let b := ((CombatDeclaration.attackers rival).reserve s).board
  let sources := b.combatCostSources
  rival.all fun a => (attackCharges b sources a).all elected.contains

end Qedh
