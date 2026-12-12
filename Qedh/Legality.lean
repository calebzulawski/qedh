import Qedh.Rules.CR402Hand
import Qedh.Rules.CR602Activation
import Qedh.Rules.CR116SpecialActions
import Qedh.Rules.CR510Damage
import Qedh.Rules.CR704StateBased

namespace Qedh

variable {α : Type} [DecidableEq α]

/-- SBA checks precede grants of priority, including priority immediately
after casting. They do not interrupt an ongoing search or payment. -/
abbrev Ready (v : Situation α) (book : Rulebook α := .empty) : Prop :=
  v.game.procedure.allowsBasicPlay = true ∧ v.game.step ≠ .untap ∧ (v.game.window.checksState = true → pendingOn v.game v.board book = [] ∧ v.game.waiting = [])

/-- Interpret a complete order on successive boards. The legalizer can ask
for a witness from the pool. A submitted move supplies its exact expenditure. -/
def CombatPaymentOperation.payAll? (ops : List CombatPaymentOperation) (book : Rulebook α)
    (funded : State α) (payer : Player) (offered : Option (List Mana)) : Option (State α × List Mana) := do
  let result ← ops.foldlM (init := (funded, [])) fun (st,spent) op => do
    match op with
    | .spend cost =>
      let units ← match offered with
        | some units => some units
        | none => chooseFromPool? book st payer cost
      let (_,paid) ← payFromPool? book st payer cost units
      return (paid,units)
    | .payLife n => return (← payLife? book st payer n, spent)
    | .move bound =>
      let (paid,_,_) ← bound.pay? book st payer
      return (paid,spent)
  guard (offered.all (· == result.2))
  return result

/-- CR 508.1h–j, 509.1d–f. Lock each price against the post-tap board,
then find actual mana activations under which the chosen payment order works. -/
def PreparedCombat.payment? (prepared : PreparedCombat α) (book : Rulebook α) (p : Player)
    (choices : List CombatCostChoice) (order : List CombatPaymentPart) : Option Payment := do
  if choices.isEmpty && order.isEmpty && prepared.charges.isEmpty then return {}
  let costs ← prepared.lock? choices
  let ops ← LockedCombatCost.paymentOrder? costs order
  let mana := (LockedCombatCost.total costs).mana
  let paying := if mana == {} then prepared.position else {prepared.position with window := .manaPayment p}
  findFunding? book paying p mana fun st => do
    guard (mana == {} || (chooseFromPool? book st p mana).isSome)
    return (← CombatPaymentOperation.payAll? ops book st p none).2

def Admissible (v : Situation α) (book : Rulebook α) : Action → Prop
  | .pass => HasPriority v
  | .special action => HasPriority v ∧ Present (prepareSpecial? book v action) (SpecialPayable book v.actor)
  | .cast r ts method choices modes face =>
    Present (v.board.lookup r) (fun o => Castable v book o ts method choices (modes := modes) (face := face))
  | .activate r i ts choices mode modes => Activatable v book r i ts choices mode modes
  | .tapForMana r m =>
    (HasPriority v ∨ v.game.window = .manaPayment v.actor) ∧
    Present (v.board.lookup r) (fun o => m ∈ availableOutputs v o)
  | .attack rs costs order => v.game.window = .turnAction ∧ v.game.step = .attackers ∧ v.actor = v.game.active ∧
    AttackersOK v.game v.board v.actor rs ∧
    (((CombatDeclaration.attackers (rs.map fun r => ⟨r, .player v.actor.opponent⟩)).prepare v.game).payment? book v.actor costs order).isSome = true
  | .attackDefenders attacks costs order => v.game.window = .turnAction ∧ v.game.step = .attackers ∧ v.actor = v.game.active ∧
    AttackDeclarationOK v.game v.board v.actor attacks ∧
    (((CombatDeclaration.attackers attacks).prepare v.game).payment? book v.actor costs order).isSome = true
  | .block bs costs order => v.game.window = .turnAction ∧ v.game.step = .blockers ∧ v.actor = v.game.active.opponent ∧
    BlockersOK v.game v.board bs ∧ (((CombatDeclaration.blockers bs).prepare v.game).payment? book v.actor costs order).isSome = true
  | .damage hits => (v.game.step = .firstDamage ∨ v.game.step = .damage) ∧
    acceptsCombatDamage v.game v.board v.actor hits = true
  | .discard rs =>
    let hand := v.board.handCards v.actor
    let excess := v.board.excessHandCards book v.actor (v.game.baseMaximumHandSize v.actor)
    v.game.window = .turnAction ∧ v.game.step = .cleanup ∧ v.actor = v.game.active ∧
      0 < excess ∧ rs.Nodup ∧ rs.length = excess ∧ rs.all (fun r => (hand.lookup r).isSome) = true

instance (v : Situation α) (book : Rulebook α) (a : Action) : Decidable (Admissible v book a) := by
  cases a <;> unfold Admissible <;> infer_instance

/-- The public judgment always builds its own derived board from the supplied state. -/
def Legal (book : Rulebook α) (s : State α) (p : Player) (a : Action) : Prop :=
  let v : Situation α := ⟨s, s.board, p⟩
  s.outcome = none ∧ Ready v book ∧ vetoed v book a = false ∧ Admissible v book a

instance (book : Rulebook α) (s : State α) (p : Player) (a : Action) :
    Decidable (Legal book s p a) := by unfold Legal; infer_instance

/-- CR 118.6. Check whether casting may be proposed through announcement
and target selection. Completing the move also needs an actual payment. -/
def canProposeCast (book : Rulebook α) (s : State α) (p : Player) (r : Ref) (ts : List Target)
    (method : CastMethod := .ordinary) (choices : AnnouncementChoices := {}) (modes : ModeChoices := [])
    (face : CastFace := .front) : Bool :=
  let v : Situation α := ⟨s,s.board,p⟩
  s.outcome.isNone && decide (Ready v book) && !vetoed v book (.cast r ts method choices modes face) &&
    (v.board.lookup r).any fun o => decide (Castable v book o ts method choices .proposal modes face)

def isLegal (book : Rulebook α) (s : State α) (p : Player) (a : Action) : Bool :=
  decide (Legal book s p a)

variable {book : Rulebook α} {s t u : State α} {p : Player} {a : Action}

@[simp] theorem isLegal_iff : isLegal book s p a = true ↔ Legal book s p a :=
  decide_eq_true_iff

theorem veto_overrides (h : vetoed ⟨s, s.board, p⟩ book a = true) : ¬ Legal book s p a := by
  intro legal
  have := legal.2.2.1
  simp_all

theorem priority_requires_stable (atPriority : s.window = .priority holder)
    (h : Legal book s p a) : Stable s book := by
  exact (h.2.1.2.2 (by simp [atPriority, Window.checksState])).1

end Qedh
