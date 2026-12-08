import Qedh.Rules.CR118Costs
import Qedh.ResourcePayment

namespace Qedh

variable {α : Type} [DecidableEq α]

/-- A choice at CR 601.2g/h records which sources tap and exactly which mana
is spent. Unspent floating mana remains available to later actions. -/
structure Payment where
  taps : List (Ref × Mana) := []
  spent : List Mana := []
  deriving DecidableEq, Repr

def produceMana (s : State α) (p : Player) (r : Ref) (m : Mana) (book : Rulebook α := .empty) : State α :=
  let produced := {s.edit r (fun c => {c with tapped := true}) with mana := s.mana.set p (m :: s.mana p)}
  let observed := recordEvent book produced (.tappedForMana p r m)
  recordEventOn book produced.board observed (.resolved ⟨.tapForMana r m, p, []⟩)

structure ManaPaymentReport where
  payer : Player
  spent : List Mana
  announcedMana : List Mana
  deriving DecidableEq, Repr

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
  guard (spent.length == cost.exact.length + cost.generic && decide (Payable spent required))
  let remaining ← ResourcePayment.withdraw? (funded.mana p) spent
  let next := {funded with mana := funded.mana.set p remaining, window := .priority p, passed := false}
  return (⟨p, spent, if spent.isEmpty then [] else remaining⟩, next)

end Qedh
