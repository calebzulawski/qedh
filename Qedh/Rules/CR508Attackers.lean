import Qedh.World
import Qedh.Rules.CR302Creatures
import Qedh.Rules.CR506Combat
import Qedh.Rules.CR506CombatCosts
import Qedh.Rules.CR701Detain

namespace Qedh

/-- CR 508.1a/c. Check the attacking creature independently of its defender. -/
def canAttack (b : Board α) (p : Player) (r : Ref) : Bool :=
  (combatant b p r).any fun o => !o.card.tapped && !o.card.isDetained && !o.values.face.keywords.contains .defender &&
    o.canUseCreatureSymbols p

abbrev AttackRestrictions (b : Board α) (p : Player) (rs : List Ref) : Prop :=
  rs.Nodup ∧ rs.all (canAttack b p) = true ∧
  b.combatLimit (fun | .maximumAttackers n => some n | _ => none) rs.length = true ∧
  rs.all (fun r => (b.lookup r).any fun o => o.values.face.abilities.all fun
    | .combatRestriction (.minimumAttackers n) => rs.length ≥ n
    | _ => true) = true

/-- Each eligible attacker can stay back or choose a legal player, planeswalker or battle. A declaration names each attacker at most once. -/
private def eligibleAttackers (b : Board α) (p : Player) :=
  (b.filter (fun o => o.zone == .battlefield && canAttack b p o.ref)).map Object.ref

def attackOptions (b : Board α) (p : Player) : List (List Attack) :=
  let destinations := b.attackDestinations p
  (eligibleAttackers b p).map fun r => destinations.map (⟨r, ·⟩)

abbrev FeasibleAttacks (b : Board α) (p : Player) (attacks : List Attack) : Prop :=
  AttackRestrictions b p (attacks.map Attack.attacker) ∧ attacks.all (legalDefender b p ·.defender) = true

theorem feasible_attacks_represented {b : Board α} (h : FeasibleAttacks b p attacks) :
    ∃ d ∈ combatSelections (attackOptions b p), d.Perm attacks := by
  apply combatSelections_complete Attack.attacker _ _ _ h.1.1
  intro a ha
  have can := List.all_eq_true.mp h.1.2.1 a.attacker (List.mem_map_of_mem ha)
  obtain ⟨o,found,_⟩ := (Option.any_eq_true _ _).mp can
  obtain ⟨member,refEq,onField,_⟩ := combatant_on_field found
  refine ⟨List.mem_map.mpr ⟨o,List.mem_filter.mpr ⟨member,by simp [onField,refEq,can]⟩,refEq⟩, ?_⟩
  exact List.mem_map.mpr ⟨a.defender,mem_attackDestinations_of_legal (List.all_eq_true.mp h.2 a ha),rfl⟩

def attackRequirements (b : Board α) (rows : List (List Attack)) (rules : List CombatDemand) :=
  rules.flatMap fun source => match source.rule with
    | .attack creatures defender => rows.filterMap fun row => do
      let first ← row.head?
      guard (source.matchesCombatant b creatures first.attacker)
      return row.filter fun a => defender.accepts b source.source source.controller a.defender
    | _ => []

/-- CR 506.7. Snapshot active attack requirements on the declaration board.
Eligibility, declaration restrictions and attack payments are separate checks. -/
def Board.requiredAttackers (board : Board α) (player : Player) : List Ref :=
  let demands := board.combatRequirements.filterMap fun demand =>
    match demand.rule with
    | .attack creatures _ => some (demand, creatures)
    | _ => none
  if demands.isEmpty then [] else
  board.filterMap fun object =>
    if object.zone == .battlefield && object.values.controller == some player &&
      object.values.face.types.contains .creature &&
      demands.any (fun (demand, creatures) => demand.matchesCombatant board creatures object.ref) then
      some object.ref
    else none

def attackRequirementsMet (s : State α) (b : Board α) (p : Player) (attacks : List Attack) : Bool :=
  let rules := b.combatRequirements
  if !rules.any (fun d => match d.rule with | .attack .. => true | _ => false) then true else
    let rows := attackOptions b p
    let elected := ((CombatDeclaration.attackers attacks).prepare s).charges
    maximizesCombat rows (attackRequirements b rows rules)
      (fun d => decide (FeasibleAttacks b p d ∧ usesElectedAttackCosts s elected d = true)) attacks

abbrev AttackDeclarationOK (s : State α) (b : Board α) (p : Player) (attacks : List Attack) : Prop :=
  FeasibleAttacks b p attacks ∧ attackRequirementsMet s b p attacks = true

abbrev AttackersOK (s : State α) (b : Board α) (p : Player) (rs : List Ref) : Prop :=
  AttackDeclarationOK s b p (rs.map fun r => ⟨r, .player p.opponent⟩)

theorem legal_attackers_distinct {b : Board α} {p : Player} {rs : List Ref}
    (h : AttackersOK s b p rs) : rs.Nodup := by simpa [List.map_map, Function.comp_def] using h.1.1.1

/-- CR 508.1k/m. After payment the remaining attackers enter combat together. -/
def finishAttack [DecidableEq α] (book : Rulebook α) (s : State α) (attacks : List Attack)
    (required : List Ref) : State α :=
  let b := s.board
  let attacks := attacks.filter fun a => (combatant b s.active a.attacker).isSome
  let rs := attacks.map Attack.attacker
  let defenders := attacks.filterMap fun a => match a.defender with
    | .object r => some ({attacker := a.attacker, defender := r} : PermanentAttack) | _ => none
  let history := ⟨s.turn, s.active, attacks, required⟩ :: s.attackHistory
  let declared := {s with attackers := rs
                          attackHistory := history
                          attackedPermanents := s.attackedPermanents.filter (!rs.contains ·.attacker) ++ defenders
                          removedCreatures := s.removedCreatures.filter (!rs.contains ·)
                          passed := false, window := .priority s.active}
  if attacks.isEmpty then declared else recordEvent book declared (.attackersDeclared s.active attacks)

/-- Apply the tap and declaration parts without intervening costs. -/
def declareAttack [DecidableEq α] (book : Rulebook α) (s : State α) (attacks : List Attack) : State α :=
  let tapped := recordTaps book s ((CombatDeclaration.attackers attacks).reserve s) (attacks.map Attack.attacker)
  finishAttack book tapped attacks (s.board.requiredAttackers s.active)

end Qedh
