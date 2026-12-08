import Qedh.Rules.CR500Turn
import Qedh.Rules.CR608Resolution
import Qedh.Rules.CR805TeamPriority

namespace Qedh

variable {α : Type} [DecidableEq α]

inductive PriorityCheckpoint
  | stateBased (batch : List StateBasedAction) | stackTriggers (actor : Player) | grant (holder : Player)
  deriving DecidableEq, Repr

/-- CR 117.5. A priority window records who is due to receive it. This
query reports whether that player can act yet, or which work precedes it. -/
def State.priorityCheckpoint? (s : State α) (book : Rulebook α := .empty) : Option PriorityCheckpoint := do
  guard (s.outcome.isNone && s.step != .untap)
  let .priority p := s.window | none
  let batch := pending s book
  if !batch.isEmpty then return .stateBased batch
  if s.waiting.isEmpty then return .grant p
  return .stackTriggers (← s.nextTriggerController?)

def State.priorityHolder? (s : State α) (book : Rulebook α := .empty) : Option Player := do
  let .grant p ← s.priorityCheckpoint? book | none
  return p

theorem State.priorityHolder_iff (s : State α) (p : Player) (book : Rulebook α := .empty) :
    s.priorityHolder? book = some p ↔ s.outcome = none ∧ s.step ≠ .untap ∧ s.window = .priority p ∧ pending s book = [] ∧ s.waiting = [] := by
  by_cases untap : s.step = .untap
  · simp [State.priorityHolder?, State.priorityCheckpoint?, untap, guard, failure]
  cases over : s.outcome <;> cases w : s.window <;>
    simp [State.priorityHolder?, State.priorityCheckpoint?, over, w, untap, guard, failure]
  cases pending s book <;> cases s.waiting <;> cases s.nextTriggerController? <;> simp

inductive PassOutcome (holder object : Type)
  | transfer (next : holder) | resolve (top : object) | endStep (ending : TurnStep)
  deriving DecidableEq, Repr

abbrev PassResult (α : Type) := PassOutcome Player (StackObject α)

/-- CR 117.4. A pass inspects the top object only after every side has passed.
The caller supplies the current step and the stack of its game. -/
@[macro_inline] def passOutcome (next : Option holder) (step : TurnStep) (top : Option object) : PassOutcome holder object :=
  match next with
  | some holder => .transfer holder
  | none => match top with | some obj => .resolve obj | none => .endStep step

structure RoundPass (ι obj : Type) where
  round : PriorityRound ι
  announcements : List (ι × List Mana)
  result : PassOutcome (PrioritySide ι) obj
  deriving DecidableEq, Repr

/-- CR 117.3d/4, 805.5b. All members of the current side decline. Each
member announces their own unspent mana before any resolution or step end. -/
def PriorityRound.passWithAnnouncements? [DecidableEq ι] (round : PriorityRound ι) (decline : List ι)
    (pools : List (ι × List Mana)) (step : TurnStep) (stack : List obj) :
    Option (RoundPass ι obj) := do
  let next ← round.pass? decline
  let announced := round.holders.map fun p => (p, (pools.lookup p).getD [])
  return ⟨next, announced, passOutcome next.remaining.head? step stack.head?⟩

structure PriorityPass (α : Type) where
  actor : Player
  announcedMana : List Mana
  result : PassResult α
  deriving DecidableEq, Repr

/-- CR 106.4b, 117.3d/4. Sample the public mana pool before a second
pass can end the step and empty it. -/
def describePass (s : State α) (p : Player) : PriorityPass α :=
  ⟨p, s.mana p, passOutcome (if s.passed then none else some p.opponent) s.step s.stack.head?⟩

omit [DecidableEq α] in
/-- The live duel's single pass flag gives exactly the announcements and
stack decision of the general seating rule, for every state. -/
theorem duel_pass_agrees (s : State α) (p : Player) :
    let start := duelSeating.priorityRound false p
    let round := if s.passed then {start with remaining := [.player p]} else start
    let pass := describePass s p
    (round.passWithAnnouncements? [p] [(p,s.mana p)] s.step s.stack).map (fun x => (x.announcements,x.result)) =
      some ([(p,pass.announcedMana)], match pass.result with
        | .transfer next => .transfer (.player next) | .resolve top => .resolve top | .endStep step => .endStep step) := by
  cases passed : s.passed <;> cases p <;> cases top : s.stack.head? <;>
    simp [passed, describePass, passOutcome, PriorityRound.passWithAnnouncements?, top] <;> rfl

/-- CR 117.3–4. After two consecutive passes, resolve only the top object
or advance one step. Every intervening player action resets the pass count. -/
def passPriority (book : Rulebook α) (s : State α) (p : Player) : State α :=
  match (describePass s p).result with
  | .transfer next => {s with window := .priority next, passed := true}
  | .resolve top => resolveTop book s top
  | .endStep _ => advanceStep s book

theorem first_pass_transfers (book : Rulebook α) (s : State α) (p : Player) (h : s.passed = false) :
    passPriority book s p = {s with window := .priority p.opponent, passed := true} := by
  simp [passPriority, describePass, passOutcome, h]

theorem consecutive_passes (book : Rulebook α) (s : State α) (p : Player) (h : s.passed = true) :
    passPriority book s p = (match s.stack.head? with
      | some top => resolveTop book s top | none => advanceStep s book) := by
  cases top : s.stack.head? <;> simp [passPriority, describePass, passOutcome, h, top]

end Qedh
