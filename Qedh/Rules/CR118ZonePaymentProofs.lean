import Qedh.Rules.CR118ZonePayments
import Qedh.Rules.CR118PaymentProofs

namespace Qedh

/-! Binding connects a cost occurrence to a chosen object. Checking whether that object
can actually pay the cost is a subsequent operation on the game state. -/

private theorem mapM_binding_iff {bindOne : α → Option β} {choice : β → α} {valid : β → Prop}
    (one : ∀ a b, bindOne a = some b ↔ choice b = a ∧ valid b) (answers : List α) (bound : List β) :
    answers.mapM bindOne = some bound ↔ bound.map choice = answers ∧ ∀ b ∈ bound, valid b := by
  induction answers generalizing bound with
  | nil => cases bound <;> simp
  | cons a rest ih =>
    cases bound with
    | nil =>
      simp [List.mapM_cons, Option.bind_eq_some_iff]
    | cons b bs =>
      simp [List.mapM_cons, Option.bind_eq_some_iff, one, ih, and_assoc, and_left_comm, and_comm]
      constructor
      · rintro ⟨_,hv,hc,rfl,hs⟩
        exact ⟨hv,hc,hs⟩
      · rintro ⟨hv,hc,hs⟩
        exact ⟨b,hv,hc,rfl,hs⟩

/-- The information a binding must preserve about its printed cost. -/
private def matchesComponent (costs : List ZoneCost) (source : Ref) (b : BoundZoneCost) : Prop :=
  costs[b.component]? = some b.cost ∧ b.cost.allowsObject source b.object

private theorem option_failure : (failure : Option α) = none := rfl

private theorem component_iff (costs : List ZoneCost) (source : Ref) (answer : Nat × Ref) (b : BoundZoneCost) :
    (do
      let (i,r) := answer
      let spec ← costs[i]?
      guard (spec.allowsObject source r)
      pure (⟨i,spec,r⟩ : BoundZoneCost)) = some b ↔
      (b.component,b.object) = answer ∧ matchesComponent costs source b := by
  rcases answer with ⟨i,r⟩
  rcases b with ⟨j,cost,obj⟩
  cases found : costs[i]? with
  | none => simp [matchesComponent,found]; grind
  | some spec =>
    by_cases h : spec.allowsObject source r <;>
      simp [matchesComponent,found,guard,h,option_failure] <;> grind

/-- CR 601.2h and 602.2b. An explicitly ordered list binds exactly when its indices
are distinct, it has the declared size, and every resulting entry preserves the
chosen object and the printed cost, including whether it may name the source. -/
theorem ZoneCost.bind_explicit_iff (costs : List ZoneCost) (source : Ref)
    (answers : List (Nat × Ref)) (explicit : answers ≠ []) (bound : List BoundZoneCost) :
    bindPayments? costs source answers = some bound ↔
      answers.length = costs.length ∧ (answers.map Prod.fst).Nodup ∧
      bound.map (fun b => (b.component,b.object)) = answers ∧
      ∀ b ∈ bound, costs[b.component]? = some b.cost ∧ b.cost.allowsObject source b.object := by
  simp only [bindPayments?, List.isEmpty_iff, explicit, ↓reduceIte, pure_bind]
  by_cases ok : answers.length = costs.length ∧ (answers.map Prod.fst).Nodup
  · simp [guard,ok.1,ok.2]
    simpa [guard,matchesComponent] using mapM_binding_iff (component_iff costs source) answers bound
  · simp [guard,ok,option_failure]
    grind

private theorem perm_of_distinct_assignment (chosen declared : List Nat) (unique : chosen.Nodup)
    (size : chosen.length = declared.length) (inside : chosen ⊆ declared) : chosen.Perm declared := by
  induction chosen generalizing declared with
  | nil => cases declared <;> simp_all
  | cons i rest ih =>
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp unique
    have member : i ∈ declared := inside List.mem_cons_self
    apply (List.cons_perm_iff_perm_erase).mpr
    refine ⟨member, ih (declared.erase i) unique ?_ ?_⟩
    · rw [List.length_erase_of_mem member]
      simp at size
      omega
    · intro j hj
      rw [List.mem_erase_of_ne (by intro eq; exact fresh (eq ▸ hj))]
      exact inside (List.mem_cons_of_mem i hj)

/-- CR 601.2h and 602.2b. Every successful binding, including an implicit source-only payment, covers all
declared occurrences exactly once. Repeated identical costs remain distinct by index. -/
theorem ZoneCost.bound_components_perm (costs : List ZoneCost) (source : Ref)
    (answers : List (Nat × Ref)) (bound : List BoundZoneCost)
    (paid : bindPayments? costs source answers = some bound) :
    (bound.map BoundZoneCost.component).Perm (List.range costs.length) := by
  unfold bindPayments? at paid
  split at paid <;> simp only [bind, Option.bind_eq_some_iff, pure, guard, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at paid
  all_goals
    obtain ⟨choices, _, _, accepted, allBound⟩ := paid
    have ok : choices.length = costs.length ∧ (choices.map Prod.fst).Nodup := by
      split at accepted
      · assumption
      · cases accepted
    have checked := mapM_binding_iff (component_iff costs source) choices bound
    simp only [bind, pure, guard, beq_iff_eq] at checked
    obtain ⟨order, valid⟩ := checked.mp allBound
    have indices : bound.map BoundZoneCost.component = choices.map Prod.fst := by
      rw [← order, List.map_map]
      rfl
    apply perm_of_distinct_assignment
    · simpa only [indices] using ok.2
    · simp [indices, ok.1]
    · intro i member
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp member
      exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp (valid b hb).1).choose

/-- CR 118.10. A successful zone payment consumes its precise incarnation,
even when a replacement changes the destination. Any immediately following
component trying to pay with that same reference must fail. -/
theorem BoundZoneCost.no_second_payment [DecidableEq α] (book : Rulebook α)
    (payer : Player) (s next : State α) (first second : BoundZoneCost) (old : Object α)
    (receipt : PaidZoneChange) {firstCycling secondCycling : Option Nat}
    (paid : first.pay? book s payer firstCycling = some (next,receipt,old))
    (same : second.object = first.object) : second.pay? book next payer secondCycling = none := by
  unfold BoundZoneCost.pay? at paid
  obtain ⟨o,found,rest⟩ := Option.bind_eq_some_iff.mp paid
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨record,recorded,result⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj result
  obtain ⟨arrived,successor,_⟩ := Option.bind_eq_some_iff.mp recorded
  have identity : old.ref = first.object := eq_of_beq (List.find?_some (p := fun o : Object α => o.ref == first.object) found)
  have gone := State.stale_of_successor _ _ successor
  rw [← identity] at same
  simp only [BoundZoneCost.pay?, same, gone]
  rfl

/-- CR 118.9d. Selecting a different base price, including a free price,
preserves the zone components from the same active adjustments and elections. -/
theorem declared_zone_costs_independent_of_base
    (first : declareCost? changes base₁ allow₁ choices₁ spend₁ = some d₁)
    (second : declareCost? changes base₂ allow₂ choices₂ spend₂ = some d₂)
    (elections : choices₁.additions = choices₂.additions) (printed : List ZoneCost) :
    d₁.zoneCosts printed = d₂.zoneCosts printed := by
  simp only [CostDeclaration.zoneCosts, CostDeclaration.chosenAdjustments,
    (declareCost_preserves_choices first).2.1, (declareCost_preserves_choices second).2.1,
    (declareCost_preserves_choices first).2.2.1, (declareCost_preserves_choices second).2.2.1,
    elections]

/-- CR 601.2h. Successful prefixes feed their actual board to later
components. Failure in either part leaves no committed result. -/
theorem payZoneCosts_append [DecidableEq α] (book : Rulebook α) (s : State α)
    (p : Player) (id : StackId) (first second : List BoundZoneCost) :
    payZoneCosts? book s p id (first ++ second) =
      (payZoneCosts? book s p id first).bind (fun next => payZoneCosts? book next p id second) := by
  simp [payZoneCosts?, List.foldlM_append]

/-- Once a component has a receipt, later payments leave its identity fixed.
A fresh component records both the old and the permissible new reference. -/
theorem CostDeclaration.record_payment_identity (d : CostDeclaration) (r : PaidZoneChange)
    (i : Nat) (which : PaymentIdentity) :
    (d.recordZonePayment r).paymentIdentity? i which =
      match d.zoneChanges.find? (·.component == i) with
      | some earlier => earlier.identity? which
      | none => if r.component = i then r.identity? which else none := by
  simp only [recordZonePayment, paymentIdentity?, List.find?_append]
  cases d.zoneChanges.find? (·.component == i) <;> by_cases h : r.component = i <;> simp [h]

/-- CR 400.7j, 608.2h. On an original spell or a spell copy, the bound
incarnation is the sole live operand. If it has left, only a characteristic
read can use the saved public object from that spell's own payment. -/
theorem ObjectOperand.spell_payment_after_departure (s : State α) (spell saved : Object α)
    (env : TargetBindings slots) (cost : CostDeclaration) (i : Nat) (which : PaymentIdentity)
    (locked : spell.card.declaredCost = some cost) (names : cost.paymentIdentity? i which = some saved.ref)
    (gone : s.board.lookup saved.ref = none) (recorded : (s.paymentObjects spell.ref).lookup saved.ref = some saved) :
    let operand : ObjectOperand slots := .mentioned (.zonePayment i which)
    operand.live? s (.spell spell) env = none ∧ operand.information? s (.spell spell) env = some saved := by
  simp [ObjectOperand.live?, ObjectOperand.information?, ObjectOperand.reference?, locked, names,
    ObjectReference.live?, ObjectReference.information?, gone, recorded]

end Qedh
