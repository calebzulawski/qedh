import Qedh.Rules.CR202ManaCost

namespace Qedh

/-- CR 107.3i, 202.3e. Every printed X contributes the same announced
number to mana value, regardless of where other symbols appear. -/
theorem PrintedManaCost.value_at_x (cost : PrintedManaCost) (x : Nat) :
    cost.value x = cost.value 0 + cost.symbols.count .variable * x := by
  have symbols (ss : List ManaSymbol) :
      (ss.map (ManaSymbol.value x)).sum =
        (ss.map (ManaSymbol.value 0)).sum + ss.count .variable * x := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      cases s <;> simp [ManaSymbol.value, ih, Nat.add_mul] <;> omega
  simp only [PrintedManaCost.value, symbols cost.symbols, Nat.add_assoc]

private def addGeneric (n : Nat) (price : ResourceCost) : ResourceCost :=
  {price with mana.generic := price.mana.generic + n}

private theorem plus_addGeneric (a b : ResourceCost) (n : Nat) :
    a.plus (addGeneric n b) = addGeneric n (a.plus b) := by
  simp [ResourceCost.plus, Cost.plus, addGeneric, Nat.add_assoc]

private theorem resolve_at_x (x : Nat) (ss : List ManaSymbol) (choices : List SymbolPayment) :
    resolveSymbols? x ss choices =
      (resolveSymbols? 0 ss choices).map (addGeneric (ss.count .variable * x)) := by
  induction ss generalizing choices with
  | nil =>
    cases choices <;> simp [resolveSymbols?, addGeneric]
  | cons s tail ih =>
    by_cases isX : s = .variable
    · subst s
      simp only [resolveSymbols?, ManaSymbol.paymentOptions, List.count_cons, beq_self_eq_true,
        ↓reduceIte, Nat.add_mul, Nat.one_mul, ih, bind, Option.bind, pure]
      cases resolveSymbols? 0 tail choices <;>
        simp [SymbolPayment.resources, ResourceCost.plus, Cost.plus, addGeneric] <;> omega
    · have fixed : s.paymentOptions x = s.paymentOptions 0 := by cases s <;> simp_all [ManaSymbol.paymentOptions]
      simp only [resolveSymbols?, fixed, List.count_cons, beq_iff_eq, isX, ↓reduceIte,
        Nat.add_zero]
      cases s.paymentOptions 0 with
      | nil => rfl
      | cons first others =>
        cases others with
        | nil =>
          rw [ih]
          cases resolveSymbols? 0 tail choices <;> simp [plus_addGeneric]
        | cons second rest =>
          cases choices with
          | nil => rfl
          | cons chosen remaining =>
            dsimp only
            split
            · rw [ih]
              cases resolveSymbols? 0 tail remaining <;> simp [plus_addGeneric]
            · rfl

/-- CR 107.3a,i. Given a binder for X, the same symbol decisions that pay
at zero pay at X with exactly one additional generic X per printed occurrence.
The chosen colors and life components are preserved, including for hybrids. -/
theorem PrintedManaCost.payment_at_x (cost : PrintedManaCost) (x : Nat)
    (choices : List SymbolPayment) (externalX : Bool)
    (bound : x = 0 ∨ .variable ∈ cost.symbols ∨ externalX = true) :
    cost.payment? x choices externalX = (cost.payment? 0 choices externalX).map
      (fun price => {price with mana.generic := price.mana.generic + cost.symbols.count .variable * x}) := by
  simp only [PrintedManaCost.payment?, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem,
    or_assoc, bound, true_or, guard, ↓reduceIte, pure_bind]
  split
  · rename_i empty
    simp at empty
    simp [empty.1]
  · rw [resolve_at_x x]
    cases resolveSymbols? 0 cost.symbols choices <;> simp [addGeneric, ResourceCost.plus, Cost.plus, Nat.add_assoc]

end Qedh
