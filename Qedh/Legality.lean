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
  v.game.step ≠ .untap ∧ (v.game.window.checksState = true → pendingOn v.game v.board book = [] ∧ v.game.waiting = [])

/-- CR 508.1h–j and 509.1d–f. Affordability uses the position after
attackers tap and the fixed price of this declaration. -/
def PreparedCombat.payable (prepared : PreparedCombat α) (book : Rulebook α) (p : Player) : Bool :=
  if prepared.charges.isEmpty then true else
    let cost := prepared.total
    let paying := {prepared.position with window := .manaPayment p}
    let b := paying.board
    (cost.life == 0 || canPayLife (paying.life p) cost.life (b.blocksLife book p .pay || b.blocksLife book p .lose)) &&
      (cost.mana == {} || decide (CanFund (b.spendableMana book p cost.mana) (paying.mana p) (fundingSources ⟨paying,b,p⟩ book)))

def Admissible (v : Situation α) (book : Rulebook α) : Action → Prop
  | .pass => HasPriority v
  | .special action => HasPriority v ∧ Present (prepareSpecial? book v action) (SpecialPayable book v.actor)
  | .cast r ts method choices modes => Present (v.board.lookup r) (fun o => Castable v book o ts method choices (modes := modes))
  | .activate r i ts choices mode modes => Activatable v book r i ts choices mode modes
  | .tapForMana r m =>
    (HasPriority v ∨ v.game.window = .manaPayment v.actor) ∧
    Present (v.board.lookup r) (fun o => m ∈ availableOutputs v o)
  | .attack rs => v.game.window = .turnAction ∧ v.game.step = .attackers ∧ v.actor = v.game.active ∧
    AttackersOK v.game v.board v.actor rs ∧
    ((CombatDeclaration.attackers (rs.map fun r => ⟨r, .player v.actor.opponent⟩)).prepare v.game).payable book v.actor = true
  | .attackDefenders attacks => v.game.window = .turnAction ∧ v.game.step = .attackers ∧ v.actor = v.game.active ∧
    AttackDeclarationOK v.game v.board v.actor attacks ∧
    ((CombatDeclaration.attackers attacks).prepare v.game).payable book v.actor = true
  | .block bs => v.game.window = .turnAction ∧ v.game.step = .blockers ∧ v.actor = v.game.active.opponent ∧
    BlockersOK v.game v.board bs ∧ ((CombatDeclaration.blockers bs).prepare v.game).payable book v.actor = true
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
    (method : CastMethod := .ordinary) (choices : AnnouncementChoices := {}) (modes : ModeChoices := []) : Bool :=
  let v : Situation α := ⟨s,s.board,p⟩
  s.outcome.isNone && decide (Ready v book) && !vetoed v book (.cast r ts method choices modes) &&
    (v.board.lookup r).any fun o => decide (Castable v book o ts method choices .proposal modes)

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
  exact (h.2.1.2 (by simp [atPriority, Window.checksState])).1

end Qedh
