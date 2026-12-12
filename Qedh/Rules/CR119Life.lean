import Qedh.Rules.CR603Events

namespace Qedh

def Board.blocksLife [DecidableEq α] (board : Board α) (book : Rulebook α) (p : Player)
    (kind : LifeRestriction) : Bool :=
  board.any fun o =>
    let ctrl := o.controllerOrOwner
    o.values.face.abilities.any fun a => match o.activeText? book a with
      | some (.staticRules rules) => rules.lifeRestrictions.any fun (who, k) => k == kind && who.includes ctrl p
      | _ => false

def Board.permitsLifeChange [DecidableEq α] (board : Board α) (book : Rulebook α)
    (p : Player) (delta : Int) : Bool :=
  if delta > 0 then !board.blocksLife book p .gain
  else if delta < 0 then !board.blocksLife book p .lose
  else true

/-- CR 119.10, 614.5. Each applicable occurrence multiplies one source's
gain once. The product is independent of the ordering of these replacements. -/
def Board.lifeGainFactor [DecidableEq α] (board : Board α) (book : Rulebook α) (p : Player) : Nat :=
  (board.flatMap fun obj => obj.values.face.abilities.flatMap fun ability =>
    match obj.activeText? book ability with
    | some (.staticRules rules) => rules.lifeGainMultipliers.filterMap fun (who, factor) =>
        if who.includes obj.controllerOrOwner p then some factor else none
    | _ => []).foldl Nat.mul 1

/-- The actual gain or loss after applying prohibitions and replacements. -/
structure LifeChange where
  player : Player
  delta : Int
  deriving DecidableEq, Repr

def Board.proposeLifeChange [DecidableEq α] (board : Board α) (book : Rulebook α)
    (p : Player) (delta : Int) : Option LifeChange := do
  guard (board.permitsLifeChange book p delta)
  return ⟨p, if delta > 0 then delta * board.lifeGainFactor book p else delta⟩

def LifeChange.event? (source : Ref) (c : LifeChange) : Option GameEvent :=
  if c.delta > 0 then some (.gainedLife c.player c.delta.toNat source)
  else if c.delta < 0 then some (.lostLife c.player c.delta.natAbs (.effect source)) else none

def State.withLifeChanges (s : State α) (changes : List LifeChange) : State α :=
  changes.foldl (init := s) fun st change =>
    let p := change.player
    let lost := st.turnActivity.lifeLost
    {st with
      life := st.life.set p (st.life p + change.delta),
      turnActivity := {st.turnActivity with lifeLost := lost.set p (lost p + (-change.delta).toNat)}}

/-- CR 119.3–4. Keep the amount and cause available to triggered abilities. -/
private def recordLoss [DecidableEq α] (book : Rulebook α) (board : Board α) (s : State α)
    (p : Player) (amount : Nat) (cause : LifeLossCause) : State α :=
  recordEventOn book board (s.withLifeChanges [⟨p,-(amount : Int)⟩]) (.lostLife p amount cause)

def loseLifeOn [DecidableEq α] (book : Rulebook α) (board : Board α) (s : State α)
    (p : Player) (amount : Nat) (cause : LifeLossCause) : State α :=
  if amount == 0 || board.blocksLife book p .lose then s else recordLoss book board s p amount cause

/-- CR 119.3, 119.5, 119.7, 119.9–10. Only an actual gain or loss triggers. -/
def changeLifeOn [DecidableEq α] (book : Rulebook α) (board : Board α) (s : State α)
    (source : Ref) (p : Player) (delta : Int) : State α := Id.run do
  let some c := board.proposeLifeChange book p delta | return s
  let some event := c.event? source | return s
  return recordEventOn book board (s.withLifeChanges [c]) event

/-- CR 107.1b, 119.5. Negative calculated gains and losses use zero.
Setting a total uses signed arithmetic, including doubling a negative total. -/
def LifeAdjustment.delta (current amount : Int) : LifeAdjustment → Int
  | .gain => amount.toNat
  | .lose => -(amount.toNat : Int)
  | .set => amount - current

def adjustLife [DecidableEq α] (book : Rulebook α) (s : State α) (source : Ref)
    (players : List Player) (how : LifeAdjustment) (amount : Int) : State α :=
  let board := s.board
  players.foldl (fun st p => changeLifeOn book board st source p (how.delta (s.life p) amount)) s

/-- Both lists describe the same participants and the same multiset of life
totals. This also checks repeated numbers without assigning a total twice. -/
def lifeAssignmentFits [DecidableEq ι] (before after : List (ι × Int)) : Bool :=
  decide (before.map Prod.fst).Nodup && decide ((after.map Prod.fst).Perm (before.map Prod.fst)) &&
    decide ((after.map Prod.snd).Perm (before.map Prod.snd))

/-- CR 119.5, 119.7–8. Each affected player receives one of the original
totals. Test all restrictions on the same board before changing anyone's life. -/
def redistributeLife? [DecidableEq α] (book : Rulebook α) (s : State α) (source : Ref)
    (players : List Player) (assignment : List (Player × Int)) : Option (State α) := do
  guard (lifeAssignmentFits (players.map fun p => (p,s.life p)) assignment)
  let board := s.board
  let changes ← assignment.mapM fun (p, total) => board.proposeLifeChange book p (total - s.life p)
  return recordEventBatchOn book board (s.withLifeChanges changes) (changes.filterMap (·.event? source))

/-- CR 119.7–8. If either half of an exchange is impossible, neither happens. -/
def exchangeLife [DecidableEq α] (book : Rulebook α) (s : State α) (source : Ref) (a b : Player) : State α :=
  (redistributeLife? book s source [a,b] [(a,s.life b),(b,s.life a)]).getD s

/-- CR 119.4, 119.4a–b. Zero is always affordable, even at negative life. -/
def canPayLife (balance : Int) (amount : Nat) (prohibited : Bool) : Bool :=
  amount == 0 || (!prohibited && (amount : Int) ≤ balance)

/-- CR 119.4, 119.4b. A zero payment is legal even at a negative life total.
An available positive payment is deducted during the same transition. -/
def payLife? [DecidableEq α] (book : Rulebook α) (s : State α) (payer : Player) (amount : Nat) : Option (State α) := do
  if amount == 0 then return s
  let board := s.board
  guard (canPayLife (s.life payer) amount (board.blocksLife book payer .pay || board.blocksLife book payer .lose))
  return recordLoss book board s payer amount .payment

theorem payLife_zero [DecidableEq α] (book : Rulebook α) (s : State α) (payer : Player) :
    payLife? book s payer 0 = some s := by simp [payLife?]

theorem payLife_positive_iff [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player) (n : Nat) :
    (payLife? book s p (n + 1)).isSome = true ↔
      (n + 1 : Nat) ≤ s.life p ∧ s.board.blocksLife book p .pay = false ∧
        s.board.blocksLife book p .lose = false := by
  simp [payLife?, canPayLife, guard, failure]
  split <;> simp_all [and_comm]

theorem changeLife_zero [DecidableEq α] (book : Rulebook α) (b : Board α) (s : State α) (r : Ref) (p : Player) :
    changeLifeOn book b s r p 0 = s := by simp [changeLifeOn, Board.proposeLifeChange, Board.permitsLifeChange, LifeChange.event?, guard]

theorem paidLife_balance [DecidableEq α] (book : Rulebook α) (s t : State α) (payer : Player) (amount : Nat)
    (paid : payLife? book s payer amount = some t) : t.life payer = s.life payer - amount := by
  cases amount with
  | zero => simp [payLife_zero] at paid; subst t; simp
  | succ n =>
    cases payer <;> simp [payLife?, guard, failure, PerPlayer.get] at paid <;>
      split at paid <;> simp_all <;> subst t <;> rfl

end Qedh
