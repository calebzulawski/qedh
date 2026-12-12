import Qedh.Rules.CR105Colors
import Qedh.Costs

namespace Qedh

def ManaComponent.value : ManaComponent → Nat
  | .unit _ => 1 | .generic n => n

def ManaComponent.colors : ManaComponent → List Color
  | .unit (.colored c) => [c] | _ => []

def ManaSymbol.colors : ManaSymbol → List Color
  | .single p => p.colors
  | .hybrid a b => a.colors ++ b.colors
  | .phyrexian c => [c]
  | .hybridPhyrexian a b => [a,b]
  | .variable | .snow => []

def ManaSymbol.value (x : Nat) : ManaSymbol → Nat
  | .single p => p.value
  | .hybrid a b => max a.value b.value
  | .phyrexian _ | .hybridPhyrexian .. | .snow => 1
  | .variable => x

def PrintedManaCost.colors (c : PrintedManaCost) : List Color :=
  Color.normalize (c.toCost.colors ++ c.symbols.flatMap ManaSymbol.colors)

def PrintedManaCost.value (c : PrintedManaCost) (x := 0) : Nat :=
  c.generic + c.exact.length + (c.symbols.map (ManaSymbol.value x)).sum

def PrintedManaCost.combine (a b : PrintedManaCost) : PrintedManaCost :=
  {toCost := a.toCost.plus b.toCost, symbols := a.symbols ++ b.symbols}

/-- Fixed components are stored compactly. An empty printed cost represents
{0}. A zero glyph alongside other symbols is written explicitly. -/
def PrintedManaCost.glyphs (cost : PrintedManaCost) : List ManaSymbol :=
  (if cost.generic > 0 || (cost.exact.isEmpty && cost.symbols.isEmpty)
    then [.single (.generic cost.generic)] else []) ++
    cost.exact.map (fun mana => .single (.unit mana)) ++ cost.symbols

theorem PrintedManaCost.value_combine (a b : PrintedManaCost) (x : Nat) :
    (a.combine b).value x = a.value x + b.value x := by
  simp [PrintedManaCost.value, combine, Cost.plus, List.sum_append_nat]
  omega

/-- Concretize a printed symbol after the announcement. A snow payment
requires source provenance, which the ordinary mana pool cannot witness. -/
def ManaSymbol.paymentOptions (x : Nat) : ManaSymbol → List SymbolPayment
  | .single p => [.mana p]
  | .variable => [.mana (.generic x)]
  | .hybrid a b => [.mana a,.mana b]
  | .phyrexian c => [.mana (.unit (.colored c)),.life]
  | .hybridPhyrexian a b => [.mana (.unit (.colored a)),.mana (.unit (.colored b)),.life]
  | .snow => []

def SymbolPayment.resources : SymbolPayment → ResourceCost
  | .life => {life := 2}
  | .mana (.unit m) => {mana.exact := [m]}
  | .mana (.generic n) => {mana.generic := n}

/-- Only ambiguous symbols consume an announcement, in their printed order. -/
def resolveSymbols? (x : Nat) : List ManaSymbol → List SymbolPayment → Option ResourceCost
  | [], choices => if choices.isEmpty then some {} else none
  | symbol :: rest, choices => do
    match symbol.paymentOptions x with
    | [] => none
    | [one] => return one.resources.plus (← resolveSymbols? x rest choices)
    | options =>
      let p :: remaining := choices | none
      if p ∈ options then (resolveSymbols? x rest remaining).map p.resources.plus else none

/-- A nonzero X needs a binder. A second component of the same cost, such
as a variable loyalty symbol, can provide that binder. -/
def PrintedManaCost.payment? (c : PrintedManaCost) (x : Nat) (choices : List SymbolPayment)
    (externalX := false) : Option ResourceCost := do
  guard (x == 0 || c.symbols.contains .variable || externalX)
  if c.symbols.isEmpty && choices.isEmpty then return {mana := c.toCost}
  return (ResourceCost.mk c.toCost 0).plus (← resolveSymbols? x c.symbols choices)

def symbolAnnouncements (x : Nat) : List ManaSymbol → List (List SymbolPayment)
  | [] => [[]]
  | s :: ss =>
    let tails := symbolAnnouncements x ss
    match s.paymentOptions x with
    | [] => []
    | [_] => tails
    | ps => ps.flatMap fun p => tails.map (p :: ·)

/-- Combine a chosen mana-symbol price with any independent life component. -/
def ResourcePrice.payment? (price : ResourcePrice) (x : Nat) (symbols : List SymbolPayment)
    (externalX := false) : Option ResourceCost := do
  let cost ← price.mana.payment? x symbols externalX
  return {cost with life := price.life + cost.life}

/-- The play helpers can fill an omitted list of symbol choices. An explicit
list reaches the ordinary proposal validator intact. -/
def completeSymbolPayments (x : Nat) (symbols : List ManaSymbol)
    (declared : List SymbolPayment) : List (List SymbolPayment) :=
  if declared.isEmpty then symbolAnnouncements x symbols else [declared]

/-- Legality and enumeration agree for every list of printed glyphs and
every announced X. Each admitted list consumes exactly one choice per fork. -/
theorem symbolAnnouncements_iff (x : Nat) (ss : List ManaSymbol) (ps : List SymbolPayment) :
    ps ∈ symbolAnnouncements x ss ↔ (resolveSymbols? x ss ps).isSome = true := by
  induction ss generalizing ps with
  | nil => cases ps <;> simp [symbolAnnouncements, resolveSymbols?]
  | cons s ss ih =>
    cases h : s.paymentOptions x with
    | nil => simp [symbolAnnouncements, resolveSymbols?, h]
    | cons a as =>
      cases as with
      | nil =>
        simp [symbolAnnouncements, resolveSymbols?, h, ih]
        cases resolveSymbols? x ss ps <;> rfl
      | cons b bs =>
        cases ps with
        | nil => simp [symbolAnnouncements, resolveSymbols?, h, List.mem_flatMap]
        | cons p ps =>
          by_cases hp : p ∈ a :: b :: bs
          · have hp' : a = p ∨ b = p ∨ p ∈ bs := by simpa [eq_comm] using hp
            simp [symbolAnnouncements, resolveSymbols?, h, List.mem_flatMap, hp, ih] <;> grind
          · have hp' : ¬ (a = p ∨ b = p ∨ p ∈ bs) := by simpa [eq_comm] using hp
            simp [symbolAnnouncements, resolveSymbols?, h, List.mem_flatMap, hp, ih] <;> grind

/-- Every admitted announcement binds X and makes one valid choice at each
ambiguous symbol. Fixed components affect the price but add no choices. -/
theorem PrintedManaCost.payment_iff (cost : PrintedManaCost) (x : Nat)
    (payments : List SymbolPayment) (externalX : Bool) :
    (cost.payment? x payments externalX).isSome = true ↔
      (x = 0 ∨ .variable ∈ cost.symbols ∨ externalX = true) ∧
        payments ∈ symbolAnnouncements x cost.symbols := by
  rw [symbolAnnouncements_iff]
  simp [PrintedManaCost.payment?, guard, failure, or_assoc]
  split
  · rename_i hx
    simp [hx]
    split
    · obtain ⟨a,b⟩ := ‹cost.symbols = [] ∧ payments = []›
      simp [a,b,resolveSymbols?]
    · cases resolveSymbols? x cost.symbols payments <;> rfl
  · simp_all

theorem ResourcePrice.payment_iff (price : ResourcePrice) (x : Nat) (symbols : List SymbolPayment)
    (externalX : Bool) :
    (price.payment? x symbols externalX).isSome = true ↔
      (x = 0 ∨ .variable ∈ price.mana.symbols ∨ externalX = true) ∧
        symbols ∈ symbolAnnouncements x price.mana.symbols := by
  rw [← price.mana.payment_iff]
  unfold ResourcePrice.payment?
  cases price.mana.payment? x symbols externalX <;> rfl

end Qedh
