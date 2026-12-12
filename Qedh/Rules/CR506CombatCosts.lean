import Qedh.Rules.CR506Declarations
import Qedh.Rules.CR118ZonePayments
import Qedh.Rules.CR202ManaCost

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
  price : ResourcePrice
  zoneCosts : List ZoneCost := []
  deriving DecidableEq, Repr

def Board.combatCostSources (b : Board α) : List CombatCostSource :=
  b.flatMap fun o => if !o.combatTextActive then [] else
    o.values.face.abilities.zipIdx.filterMap fun (a, i) => do
      let .combatCost rule := a | none
      guard (rule.whileSource.matches b o)
      return ⟨o.ref, i, o.controllerOrOwner, rule⟩

def attackCharges (b : Board α) (sources : List CombatCostSource) (a : Attack) (optional := false) : List CombatCharge :=
  sources.filterMap fun src => do
    let (who,defender) ← match src.rule.scope with
      | .attack who defender => do guard (!optional); pure (who,defender)
      | .asAttack who defender => do guard optional; pure (who,defender)
      | _ => none
    guard (who.accepts b src.source src.controller a.attacker (b.lookup a.attacker) &&
      defender.accepts b src.source src.controller a.defender)
    return ⟨src.source, src.ability, a.attacker, none, src.rule.price, src.rule.zoneCosts⟩

def blockCharges (b : Board α) (sources : List CombatCostSource) (pair : Block) : List CombatCharge :=
  sources.filterMap fun src => do
    let accepts := fun (who : DamageObjectMatch) r => who.accepts b src.source src.controller r (b.lookup r)
    let againstAttacker ← match src.rule.scope with
      | .block who => do guard (accepts who pair.blocker); pure none
      | .blockAgainst who attacker => do
        guard (accepts who pair.blocker && accepts attacker pair.attacker)
        pure (some pair.attacker)
      | .attack .. | .asAttack .. => none
    return ⟨src.source, src.ability, pair.blocker, againstAttacker, src.rule.price, src.rule.zoneCosts⟩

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
  optionalCharges : List CombatCharge := []
  deriving DecidableEq, Repr

structure LockedCombatCost where
  charge : Nat
  resources : ResourceCost
  objects : List BoundZoneCost
  deriving DecidableEq, Repr

def PreparedCombat.elections (prepared : PreparedCombat α) (choices : List CombatCostChoice) : List CombatCostChoice :=
  let selected := choices.map CombatCostChoice.charge
  let required := (List.range prepared.charges.length).filter (!selected.contains ·)
  choices ++ required.map fun i => ({charge := i} : CombatCostChoice)

/-- Resolve each occurrence independently. Every mandatory charge is paid.
Only elected optional charges enter the total. Explicit entries retain the
payer's order, followed by mandatory charges with implicit fixed answers. -/
def PreparedCombat.lock? (prepared : PreparedCombat α) (choices : List CombatCostChoice) :
    Option (List LockedCombatCost) := do
  let all := prepared.charges ++ prepared.optionalCharges
  let indices := choices.map CombatCostChoice.charge
  guard (decide indices.Nodup)
  (prepared.elections choices).mapM fun choice => do
    let c ← all[choice.charge]?
    let price ← c.price.payment? choice.x choice.symbols
    let objects ← ZoneCost.bindPayments? c.zoneCosts c.source choice.zonePayments
    return ⟨choice.charge,price,objects⟩

def LockedCombatCost.total (costs : List LockedCombatCost) : ResourceCost :=
  costs.foldl (fun acc c => acc.plus c.resources) {}

inductive CombatPaymentOperation | spend (cost : Cost) | payLife (amount : Nat) | move (cost : BoundZoneCost)
  deriving DecidableEq, Repr

def LockedCombatCost.components (costs : List LockedCombatCost) :
    List (CombatPaymentPart × CombatPaymentOperation) :=
  let mana := (LockedCombatCost.total costs).mana
  (if mana == {} then [] else [(.mana, .spend mana)]) ++ costs.flatMap fun c =>
    (if c.resources.life == 0 then [] else [(.life c.charge, .payLife c.resources.life)]) ++
      c.objects.map fun b => (.zone c.charge b.component, .move b)

/-- Reordering locked costs can neither duplicate nor omit a payment. -/
def LockedCombatCost.paymentOrder? (costs : List LockedCombatCost) (order : List CombatPaymentPart) :
    Option (List CombatPaymentOperation) := do
  let parts := LockedCombatCost.components costs
  if order.isEmpty then return parts.map Prod.snd
  guard (decide (order.Perm (parts.map Prod.fst)))
  order.mapM fun key => parts.lookup key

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
  simp [Face.keywords, Ability.keyword?]

/-- CR 508.1f precedes 508.1h. Blockers stay untapped during preparation. -/
def CombatDeclaration.reserve (d : CombatDeclaration) (s : State α) : State α :=
  match d with
  | .attackers attacks => if attacks.isEmpty then s else
    let rs := attacks.map Attack.attacker
    let cards := s.mapObjects fun o =>
      if rs.contains o.ref && o.values.face.tapsToAttack then {o.card with tapped := true}
      else o.card
    ({s with cards} : State α).expireDurations
  | _ => s

def CombatDeclaration.prepare (d : CombatDeclaration) (s : State α) : PreparedCombat α :=
  match d with
  | .attackers [] | .blockers [] => ⟨s, [], []⟩
  | _ =>
    let reserved := d.reserve s
    let b := reserved.board
    let sources := b.combatCostSources
    let optional := match d with
      | .attackers attacks => (attacks.flatMap fun a => attackCharges b sources a true).eraseDups
      | .blockers _ => []
    ⟨reserved, d.charges b, optional⟩

/-- As a whole declaration taps, cost-granting abilities and their conditions
may change. Compare the charges each rival would actually incur. -/
def usesElectedAttackCosts (s : State α) (elected : List CombatCharge) (rival : List Attack) : Bool :=
  let b := ((CombatDeclaration.attackers rival).reserve s).board
  let sources := b.combatCostSources
  rival.all fun a => (attackCharges b sources a).all elected.contains

end Qedh
