import Qedh.Rules.CR601Casting

namespace Qedh

/-- CR 602.4. Placing an ability on the stack and changing the active effects
preserves all earlier locked prices, for any ability and any new effect list. -/
theorem State.pushAbility_preserves_prices (s : State α) (ability : AbilityInstance α)
    (targets : List Target) (effects : List (Effect α)) :
    let updated := {s.pushAbility ability targets with effects}
    updated.cards.map Card.declaredCost = s.cards.map Card.declaredCost ∧
    updated.stackAbilities.map (·.ability.declaredCost) =
      ability.declaredCost :: s.stackAbilities.map (·.ability.declaredCost) := by
  constructor
  · simp only [State.pushAbility, State.makeRoomAtTop, List.map_map]
    apply List.map_congr_left
    intro card _
    simp
    split <;> rfl
  · simp [State.pushAbility, State.makeRoomAtTop, List.map_map, Function.comp_def]

/-- CR 118.8d and 118.13a. Whichever route computes the total, the locked
declaration retains the base, adjustments, announcement and spending permission. -/
theorem declareCost_preserves_choices {changes : List CostOccurrence} {base : Option ResourceCost}
    {allow : Bool} {choices : CostChoices} {spending : ManaSpending} {d : CostDeclaration}
    (locked : declareCost? changes base allow choices spending = some d) :
    d.base = base ∧ d.adjustments = changes ∧ d.choices = choices ∧ d.spending = spending := by
  cases changes with
  | nil =>
    simp [declareCost?, guard, failure] at locked
    split at locked <;> simp_all
    cases base <;> simp_all
    subst d
    simp
  | cons first rest =>
    simp [declareCost?] at locked
    cases result : (CostSchedule.ofChanges ((first :: rest).map CostOccurrence.change)).total? base allow choices with
    | none => simp_all
    | some total => simp_all; subst d; simp

variable {α : Type} [DecidableEq α]

private theorem funding_balance (book : Rulebook α) (p : Player)
    (before after : State α) (taps : List (Ref × Mana))
    (funded : activatePaymentSources? book p before taps = some after) :
    after.mana p = manaProducedBy book p before taps ++ before.mana p ∧
      after.mana p.opponent = before.mana p.opponent := by
  induction taps generalizing before with
  | nil =>
    change some before = some after at funded
    cases funded
    simp [manaProducedBy]
  | cons head tail ih =>
    obtain ⟨r, unit⟩ := head
    by_cases legal : Legal book before p (.tapForMana r unit)
    · have rest : activatePaymentSources? book p (produceMana before p r unit book) tail = some after := by
        simpa [activatePaymentSources?, List.foldlM_cons, legal, guard] using funded
      obtain ⟨mine, other⟩ := ih _ rest
      obtain ⟨earned, unchanged⟩ := produceMana_balance before p r unit book
      exact ⟨by simpa only [manaProducedBy, List.append_assoc] using mine.trans (congrArg (_ ++ ·) earned),
        other.trans unchanged⟩
    · simp [activatePaymentSources?, List.foldlM_cons, legal, guard, failure] at funded

/-- CR 118.3a. Every payer can pay zero without activating a source or spending a unit. -/
theorem payManaReporting_zero (book : Rulebook α) (before : State α) (p : Player) :
    payManaReporting book before p {} {} =
      some (⟨p, [], []⟩, {before with window := .priority p, passed := false}) := by
  cases p <;> rfl

/-- In particular, paying a price entirely in life cannot fund a later action. -/
theorem payManaReporting_zero_no_taps (book : Rulebook α) (s : State α) (p : Player)
    (payment : Payment) (taps : payment.taps ≠ []) :
    payManaReporting book s p {} payment = none := by
  simp [payManaReporting, taps, guard, failure]

/-- At every successful payment the payer's original pool plus the units
actually produced account for both the receipt and the final pool. Units
left over retain their relative order and the other player's pool is intact. -/
theorem payManaReporting_balance (book : Rulebook α) (before after : State α) (p : Player)
    (cost : Cost) (payment : Payment) (receipt : ManaPaymentReport)
    (paid : payManaReporting book before p cost payment = some (receipt, after)) :
    let available := manaProducedBy book p before payment.taps ++ before.mana p
    available.Perm (receipt.spent ++ after.mana p) ∧ (after.mana p).Sublist available ∧
    after.mana p.opponent = before.mana p.opponent ∧ receipt.payer = p ∧ receipt.spent = payment.spent ∧
    receipt.spent.length = cost.exact.length + cost.generic ∧
    receipt.announcedMana = (if receipt.spent.isEmpty then [] else after.mana p) := by
  unfold payManaReporting at paid
  obtain ⟨_, _, allowed⟩ := Option.bind_eq_some_iff.mp paid
  obtain ⟨funded, activated, rest⟩ := Option.bind_eq_some_iff.mp allowed
  obtain ⟨_, valid, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨left, withdrawn, result⟩ := Option.bind_eq_some_iff.mp rest
  have size : payment.spent.length = cost.exact.length + cost.generic := by
    unfold guard at valid
    split at valid
    · rename_i ok
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1
    · contradiction
  obtain ⟨funds, other⟩ := funding_balance book p before funded payment.taps activated
  obtain ⟨balance, order⟩ := ResourcePayment.balance withdrawn
  rw [funds] at balance order
  by_cases noMana : payment.spent.isEmpty <;> simp only [noMana, if_true] at result
  all_goals
    injection result with same
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    cases p <;> exact ⟨balance, order, other, rfl, rfl, size, by simp [noMana] <;> rfl⟩

/-- CR 118.10 for mana. The receipts for consecutive payments and the final
pool account for the original pool and all units produced during either payment. -/
theorem payManaReporting_consecutive (book : Rulebook α) (p : Player)
    (before middle after : State α) (firstCost secondCost : Cost)
    (first second : Payment) (firstReceipt secondReceipt : ManaPaymentReport)
    (paidFirst : payManaReporting book before p firstCost first = some (firstReceipt, middle))
    (paidSecond : payManaReporting book middle p secondCost second = some (secondReceipt, after)) :
    ((manaProducedBy book p middle second.taps) ++ ((manaProducedBy book p before first.taps) ++ before.mana p)).Perm
      ((firstReceipt.spent ++ secondReceipt.spent) ++ after.mana p) := by
  have firstBalance := (payManaReporting_balance book before middle p firstCost first firstReceipt paidFirst).1
  have secondBalance := (payManaReporting_balance book middle after p secondCost second secondReceipt paidSecond).1
  let produced := (manaProducedBy book p middle second.taps)
  have regroup := List.perm_append_comm_assoc produced firstReceipt.spent (middle.mana p)
  simpa only [List.append_assoc] using
    ((firstBalance.append_left produced).trans regroup).trans (secondBalance.append_left firstReceipt.spent)

end Qedh
