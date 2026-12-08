import Qedh.Rules.CR102Players
import Qedh.Rules.CR119Life

namespace Qedh

/-- A shared total has a single balance. The individual who gained, lost or
paid life can still be identified from the action. -/
structure LifePool (ι : Type) where
  members : List ι
  balance : Int
  deriving DecidableEq, Repr

inductive LifeVariant (ι : Type)
  | ordinary | vanguard (modifiers : List (ι × Int)) | commander | brawl
  | giant | archenemy (boss : ι) (commanderOption : Bool := false)
  deriving DecidableEq, Repr

/-- CR 103.4, 119.1, 810.4/11, 904.13b. Return the opening balances for
this seating, with exactly one entry per shared total. -/
def Seating.openingLife? [DecidableEq ι] (s : Seating ι) (variant : LifeVariant ι) : Option (List (LifePool ι)) := do
  let players := s.players
  match variant with
  | .ordinary => return players.map fun p => ⟨[p],20⟩
  | .commander => return players.map fun p => ⟨[p],40⟩
  | .brawl => return players.map fun p => ⟨[p],if s.multiplayer then 30 else 25⟩
  | .vanguard modifiers =>
    guard (decide ((modifiers.map Prod.fst).Perm players))
    return ← players.mapM fun p => do return ⟨[p],20 + (← modifiers.lookup p)⟩
  | .archenemy boss commanderOption =>
    guard (players.contains boss)
    if commanderOption then return [⟨[boss],60⟩,⟨players.erase boss,60⟩]
    return players.map fun p => ⟨[p],if p == boss then 40 else 20⟩
  | .giant =>
    let first := s.yourTeam s.first.player
    let some other := players.find? (!first.contains ·) | none
    let second := s.yourTeam other
    guard (first.length ≥ 2 && first.length == second.length && decide ((first ++ second).Perm players))
    return [⟨first,15 * (first.length : Int)⟩,⟨second,15 * (second.length : Int)⟩]

def LifePool.balanceFor? [DecidableEq ι] (pool : LifePool ι) (p : ι) : Option Int :=
  if pool.members.contains p then some pool.balance else none

/-- CR 810.9g–h. Restrictions on one member's gains or losses cover the pool. -/
def LifePool.permits [DecidableEq ι] (pool : LifePool ι) (delta : Int)
    (restrictions : List (ι × LifeRestriction)) : Bool :=
  !restrictions.any fun (p,rule) => pool.members.contains p &&
    ((rule == .gain && 0 < delta) || (rule == .lose && delta < 0))

/-- CR 810.9. Apply an individual player's change to the common balance. -/
def LifePool.change? [DecidableEq ι] (pool : LifePool ι) (p : ι) (delta : Int)
    (restrictions : List (ι × LifeRestriction) := []) : Option (LifePool ι) := do
  guard (pool.members.contains p)
  return if pool.permits delta restrictions then {pool with balance := pool.balance + delta} else pool

/-- CR 810.9c–d. When several teammates would be set to particular totals,
the team chooses one of the affected players. Each entry retains that player's
proposed total, even when the proposals differ. -/
def LifePool.setOne? [DecidableEq ι] (pool : LifePool ι) (affected : List (ι × Int)) (chosen : ι)
    (restrictions : List (ι × LifeRestriction) := []) : Option (LifePool ι) := do
  guard (decide (affected.map Prod.fst).Nodup && affected.all (fun (p,_) => pool.members.contains p))
  let total ← affected.lookup chosen
  pool.change? chosen (total - pool.balance) restrictions

/-- CR 810.9e–f. Map each participating player to one distinct pool before
validating the exchange or redistribution. On failure no pool changes. -/
def LifePool.redistribute? [DecidableEq ι] (pools : List (LifePool ι)) (assignment : List (ι × Int))
    (restrictions : List (ι × LifeRestriction) := []) : Option (List (LifePool ι)) := do
  let affected ← assignment.mapM fun (p,total) => do
    let [(pool,index)] := pools.zipIdx.filter (fun (pool,_) => pool.members.contains p) | none
    guard (pool.permits (total - pool.balance) restrictions)
    return (index, pool.balance, total)
  let before := affected.map fun (index,old,_) => (index,old)
  let after := affected.map fun (index,_,total) => (index,total)
  guard (lifeAssignmentFits before after)
  return pools.zipIdx.map fun (pool,index) => {pool with balance := (after.lookup index).getD pool.balance}

/-- CR 810.9b/g/h. Check the whole payment before debiting the one shared
balance. A prohibition on losing life applies across the team. A personal
prohibition on paying life is checked for each positive contribution. -/
def LifePool.pay? [DecidableEq ι] (pool : LifePool ι) (payments : List (ι × Nat))
    (restrictions : List (ι × LifeRestriction) := []) : Option (LifePool ι) := do
  guard (payments.all fun entry => pool.members.contains entry.1)
  let amount := (payments.map Prod.snd).sum
  let blocked := restrictions.any fun (p,rule) =>
    match rule with
    | .lose => pool.members.contains p
    | .pay => payments.any fun (payer,n) => payer == p && n > 0
    | .gain => false
  guard (canPayLife pool.balance amount blocked)
  return {pool with balance := pool.balance - amount}

theorem LifePool.zero_payment [DecidableEq ι] (pool : LifePool ι) (payments : List (ι × Nat)) (restrictions)
    (members : payments.all (fun entry => pool.members.contains entry.1) = true)
    (zero : (payments.map Prod.snd).sum = 0) : pool.pay? payments restrictions = some pool := by
  simp [pay?, zero, canPayLife, guard]
  rw [if_pos members]
  rfl

theorem LifePool.paid_balance [DecidableEq ι] {pool next : LifePool ι} {payments restrictions}
    (h : pool.pay? payments restrictions = some next) :
    next.balance = pool.balance - (payments.map Prod.snd).sum := by
  simp only [pay?, guard, failure] at h
  split at h <;> simp_all
  split at h <;> simp_all
  subst next
  rfl

end Qedh
