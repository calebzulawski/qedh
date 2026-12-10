import Qedh.Rules.CR107Numbers
import Qedh.Rules.CR106Mana
import Qedh.Rules.CR106PaymentProofs

namespace Qedh.NumberExpr

/-- CR 107.1a. Rounding down gives the greatest integer at or below the
quotient, even when the numerator is negative. -/
theorem round_down_iff (expr : NumberExpr slots) (s : State α) (origin : StackObject α)
    (env : TargetBindings slots) (sticker : Option StickerId) {d : Nat} (positive : 0 < d)
    (q : Int) :
    (divide expr d .down).eval s origin env sticker = q ↔
      q * d ≤ expr.eval s origin env sticker ∧ expr.eval s origin env sticker < (q + 1) * d := by
  have nonzero : d ≠ 0 := Nat.ne_of_gt positive
  simp only [eval, beq_iff_eq, nonzero, if_false, Int.add_mul, Int.one_mul]
  exact Int.ediv_eq_iff_of_pos (by omega)

/-- CR 107.1a. Rounding up gives the least integer at or above the quotient. -/
theorem round_up_iff (expr : NumberExpr slots) (s : State α) (origin : StackObject α)
    (env : TargetBindings slots) (sticker : Option StickerId) {d : Nat} (positive : 0 < d)
    (q : Int) :
    (divide expr d .up).eval s origin env sticker = q ↔
      (q - 1) * d < expr.eval s origin env sticker ∧ expr.eval s origin env sticker ≤ q * d := by
  have nonzero : d ≠ 0 := Nat.ne_of_gt positive
  simp only [eval, beq_iff_eq, nonzero, if_false, Int.sub_mul, Int.one_mul]
  have floor := Int.ediv_eq_iff_of_pos (x := -(expr.eval s origin env sticker))
    (y := -q) (k := (d : Int)) (by omega)
  rw [Int.neg_mul] at floor
  omega

/-- CR 107.2. An undefined quotient contributes zero in either direction. -/
theorem divide_zero (expr : NumberExpr slots) (s : State α) (origin : StackObject α)
    (env : TargetBindings slots) (sticker : Option StickerId) (rounding : Rounding) :
    (divide expr 0 rounding).eval s origin env sticker = 0 := by
  simp [eval]

/-- CR 107.2. A numeric read from an object for which both current and
last known information are unavailable contributes zero to a calculation. -/
theorem missing_object_numbers (obj : ObjectOperand slots) (s : State α) (origin : StackObject α)
    (env : TargetBindings slots) (missing : obj.information? s origin env = none)
    (quantity : ObjectQuantity) (axis : StatAxis) (view : StatView) (sticker : Option StickerId) :
    (objectQuantity obj quantity).eval s origin env sticker = 0 ∧
      (powerOf obj).eval s origin env sticker = 0 ∧ (statOf obj axis view).eval s origin env sticker = 0 := by
  simp [eval, missing]

end Qedh.NumberExpr

namespace Qedh

/-- CR 107.4a–d. For a single ordinary symbol, the public price calculation
requires the named unit or the indicated number of units of any type. -/
theorem ManaComponent.payable_iff (part : ManaComponent) (pool : List Mana) :
    (∃ price, ({symbols := [.single part]} : PrintedManaCost).payment? 0 [] = some price ∧
      price.life = 0 ∧ Payable pool price.mana) ↔
      match part with
      | .unit m => m ∈ pool
      | .generic n => n ≤ pool.length := by
  cases part with
  | unit m =>
    change (∃ price : ResourceCost, some {mana.exact := [m]} = some price ∧ _) ↔ _
    simp only [Option.some.injEq, exists_eq_left', true_and]
    rw [exact_unit_payable]
    simp [Payable]
  | generic n =>
    change (∃ price : ResourceCost, some {mana.generic := 0 + n} = some price ∧ _) ↔ _
    simp [Payable]

/-- CR 107.4b. Substituting the announced number for an X gives the same
price for every continuation and every list of symbol choices. -/
theorem ManaSymbol.variable_as_generic (x : Nat) (rest : List ManaSymbol) (choices : List SymbolPayment) :
    resolveSymbols? x (.variable :: rest) choices =
      resolveSymbols? x (.single (.generic x) :: rest) choices := rfl

/-- CR 107.4d. A printed zero consumes no resources and no symbol choice,
including when the price that follows it has several possible payments. -/
theorem ManaSymbol.zero_cost (x : Nat) (rest : List ManaSymbol) (choices : List SymbolPayment) :
    resolveSymbols? x (.single (.generic 0) :: rest) choices = resolveSymbols? x rest choices := by
  cases h : resolveSymbols? x rest choices <;>
    simp [resolveSymbols?, paymentOptions, h, SymbolPayment.resources, ResourceCost.plus, Cost.plus]

/-- CR 107.4a,c. Producing a single unit has exactly one possible outcome. -/
theorem ManaComponent.produce_unit (m : Mana) : manaOutputs (some (.single (.unit m))) = [[m]] := rfl

end Qedh
