import Qedh.Rules.CR106Mana
import Qedh.Rules.CR605TriggeredMana
import Qedh.Rules.CR118Costs
import Qedh.ResourcePayment
import Qedh.Rules.CR605ManaAbilities

namespace Qedh

variable {α : Type} [DecidableEq α]

/-- A choice at CR 601.2g/h records which sources tap and exactly which mana
is spent. Unspent floating mana remains available to later actions. -/
structure Payment where
  taps : List (Ref × Mana) := []
  spent : List Mana := []
  substitutions : List ManaSubstitution := []
  spellOrder : List SpellPaymentPart := []
  deriving DecidableEq, Repr

def Payment.ordinary (p : Payment) : Bool :=
  p.substitutions.isEmpty && p.spellOrder.isEmpty

def produceMana (s : State α) (p : Player) (r : Ref) (m : Mana) (book : Rulebook α := .empty) : State α :=
  (resolveManaTap book s p r m).state

/-- Newest units appear first, as in the pool. Each later tap is evaluated
in the state left by all preceding mana abilities. -/
def manaProducedBy (book : Rulebook α) (p : Player) (s : State α) : List (Ref × Mana) → List Mana
  | [] => []
  | (r, m) :: rest =>
    let tap := resolveManaTap book s p r m
    manaProducedBy book p tap.state rest ++ tap.units

theorem produceMana_balance (s : State α) (p : Player) (r : Ref) (m : Mana) (book : Rulebook α) :
    (produceMana s p r m book).mana p = (resolveManaTap book s p r m).units ++ s.mana p ∧
      (produceMana s p r m book).mana p.opponent = s.mana p.opponent := by
  cases p <;> exact ⟨rfl, rfl⟩

structure ManaPaymentReport where
  payer : Player
  spent : List Mana
  announcedMana : List Mana
  deriving DecidableEq, Repr

def Cost.matchesExpenditure (cost spendable : Cost) (spent : List Mana) : Bool :=
  spent.length == cost.exact.length + cost.generic && decide (Payable spent spendable)

/-- Match specified symbols before generic ones. Each available unit is
either already in the pool or one tap with a choice of outputs. -/
def Payment.choose? : List (Option Mana) → List (Option Ref × List Mana) → Option Payment
  | [], _ => some {}
  | symbol :: rest, sources => sources.findSome? fun source => do
    let mana ← source.2.find? fun m => symbol.all (· == m)
    let payment ← Payment.choose? rest (sources.erase source)
    let taps := match source.1 with
      | some r => (r, mana) :: payment.taps
      | none => payment.taps
    return { taps, spent := mana :: payment.spent }

/-- Spend only from the pool at the end of the mana-ability window. -/
def payFromPool? (book : Rulebook α) (funded : State α) (p : Player) (cost : Cost) (spent : List Mana) :
    Option (ManaPaymentReport × State α) := do
  let required := funded.board.spendableMana book p cost
  guard (cost.matchesExpenditure required spent)
  let remaining ← ResourcePayment.withdraw? (funded.mana p) spent
  let next := {funded with mana := funded.mana.set p remaining, window := .priority p, passed := false}
  let observed := if spent.isEmpty then next else next.observeStateTriggers book
  return (⟨p, spent, if spent.isEmpty then [] else remaining⟩, observed)

/-- Search for actual taps when the rest of a locked cost depends on the
resulting position. Each available mana ability taps a distinct permanent. -/
def findFundingWith? (book : Rulebook α) (s : State α) (p : Player) (mana : Cost)
    (finish : State α → Option Payment) : Option Payment :=
  search s.cards.length s
where
  search (fuel : Nat) (st : State α) : Option Payment := Id.run do
    if let some payment := finish st then return some payment
    if mana == {} then return none
    match fuel with
    | 0 => return none
    | n + 1 =>
      let b := st.board
      return b.findSome? fun o => (permittedOutputs ⟨st,b,p⟩ book o).findSome? fun m => do
        let rest ← search n (produceMana st p o.ref m book)
        return {rest with taps := (o.ref,m) :: rest.taps}

def findFunding? (book : Rulebook α) (s : State α) (p : Player) (mana : Cost)
    (finish : State α → Option (List Mana)) : Option Payment :=
  findFundingWith? book s p mana (fun st => (finish st).map fun spent => {spent})

def chooseFromPool? (book : Rulebook α) (st : State α) (p : Player) (mana : Cost) : Option (List Mana) := do
  let required := st.board.spendableMana book p mana
  let pool := (st.mana p).map fun m => (none, [m])
  return (← Payment.choose? (required.exact.map some ++ List.replicate required.generic none) pool).spent

def findManaPayment? (book : Rulebook α) (s : State α) (p : Player) (mana : Cost)
    (finish : State α → Option (State α)) : Option Payment :=
  findFunding? book s p mana fun st => do
    let spent ← chooseFromPool? book st p mana
    let (_,funded) ← payFromPool? book st p mana spent
    guard (finish funded).isSome
    return spent

/-- When a tap can fund more than its own unit, search the actual successive
positions. The independent-source decision procedure suffices otherwise. -/
def Situation.planMana? (v : Situation α) (book : Rulebook α) (cost : Cost) : Option Payment :=
  if v.game.hasTapManaTrigger book then
    findFunding? book v.game v.actor cost fun st => chooseFromPool? book st v.actor cost
  else
    let pool := (v.game.mana v.actor).map fun m => (none, [m])
    let sources := (fundingPermanents v book).map fun (r, outputs) => (some r, outputs)
    let required := v.board.spendableMana book v.actor cost
    Payment.choose? (required.exact.map some ++ List.replicate required.generic none) (pool ++ sources)

abbrev Situation.CanPayMana (v : Situation α) (book : Rulebook α) (cost : Cost) : Prop :=
  if v.game.hasTapManaTrigger book then (v.planMana? book cost).isSome = true
  else CanFund (v.board.spendableMana book v.actor cost) (v.game.mana v.actor) (fundingSources v book)

end Qedh
