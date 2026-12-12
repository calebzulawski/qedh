import Qedh.Rules.CR106Payment

namespace Qedh

def ManaSubstitution.keyword : ManaSubstitution → Keyword
  | .convoke .. => .convoke
  | .delve _ => .delve
  | .improvise _ => .improvise

def Keyword.substitutesMana : Keyword → Bool
  | .convoke | .delve | .improvise => true
  | _ => false

def ManaSubstitution.color? : ManaSubstitution → Option Color
  | .convoke _ color => color
  | _ => none

/-- CR 702.51, 702.66, 702.126. A substitution uses one obligation from
the locked mana component. Only convoke can use a colored obligation. -/
def Cost.substitute? (cost : Cost) (payment : ManaSubstitution) : Option Cost := do
  match payment.color? with
  | none =>
    guard (cost.generic > 0)
    return {cost with generic := cost.generic - 1}
  | some color =>
    let kind := Mana.colored color
    guard (cost.exact.contains kind)
    return {cost with exact := cost.exact.erase kind}

def Cost.afterSubstitutions? (cost : Cost) (payments : List ManaSubstitution) : Option Cost :=
  payments.foldlM Cost.substitute? cost

theorem Cost.substitute_accounts_for_one {cost remaining : Cost} {choice : ManaSubstitution}
    (paid : cost.substitute? choice = some remaining) :
    remaining.exact.length + remaining.generic + 1 = cost.exact.length + cost.generic := by
  unfold Cost.substitute? at paid
  cases chosen : choice.color? with
  | none =>
    by_cases positive : cost.generic > 0
    · simp [chosen, guard, positive] at paid
      subst remaining
      simp only
      omega
    · simp [chosen, guard, positive, failure] at paid
  | some color =>
    by_cases contains : Mana.colored color ∈ cost.exact
    · simp [chosen, guard, contains] at paid
      subst remaining
      have shorter := List.length_erase_of_mem contains
      have positive := List.length_pos_of_mem contains
      simp only
      omega
    · simp [chosen, guard, contains, failure] at paid

theorem Cost.afterSubstitutions_accounts {cost remaining : Cost} {choices : List ManaSubstitution}
    (paid : cost.afterSubstitutions? choices = some remaining) :
    remaining.exact.length + remaining.generic + choices.length = cost.exact.length + cost.generic := by
  induction choices generalizing cost with
  | nil => cases paid; simp
  | cons first rest ih =>
    change (cost.substitute? first).bind (fun next => next.afterSubstitutions? rest) = some remaining at paid
    obtain ⟨next, firstPaid, restPaid⟩ := Option.bind_eq_some_iff.mp paid
    have one := substitute_accounts_for_one firstPaid
    have later := ih restPaid
    simp only [List.length_cons]
    omega

private def Object.canTapForSpell (o : Object α) (p : Player) (kind : CardType) : Bool :=
  o.zone == .battlefield && o.values.controller == some p && !o.card.tapped && o.values.face.types.contains kind

private def Object.canDelve (o : Object α) (p : Player) : Bool :=
  o.zone == .graveyard p && o.card.kind == .card

private def ManaSubstitution.accepts (choice : ManaSubstitution) (p : Player) (o : Object α) : Bool :=
  match choice with
  | .convoke _ color => o.canTapForSpell p .creature && color.all o.values.face.colors.contains
  | .delve _ => o.canDelve p
  | .improvise _ => o.canTapForSpell p .artifact

/-- CR 601.2h. Validate every chosen payment on the same pre-payment board.
Commit the mana component together, then observe its taps and departures. -/
def payManaWithSubstitutions? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (spell : Ref) (d : CostDeclaration) (choices : List ManaSubstitution) (spent : List Mana) : Option (State α) := do
  if choices.isEmpty then
    return (← payFromPool? book s p d.manaToSpend spent).2
  let board := s.board
  let cast ← board.lookup spell
  guard (cast.zone == .stack && decide (choices.map ManaSubstitution.object).Nodup)
  let old ← choices.mapM fun choice => do
    guard (cast.values.face.keywords.contains choice.keyword)
    let o ← board.lookup choice.object
    guard (choice.accepts p o)
    return o
  let residual ← d.total.mana.afterSubstitutions? choices
  let cost := d.spending.units residual
  guard (cost.matchesExpenditure (board.spendableMana book p cost) spent)
  let pool ← ResourcePayment.withdraw? (s.mana p) spent
  let (exiled, tapped) := choices.partition fun choice => choice.keyword == .delve
  let tapped := tapped.map ManaSubstitution.object
  let spentState := {s with mana := s.mana.set p pool, window := .priority p, passed := false}
  let changed := choices.foldl (fun st choice => match choice with
    | .delve r => st.moveToTop r .exile (before := some board)
    | .convoke r _ | .improvise r => st.edit r fun card => {card with tapped := true}) spentState
  let after := changed.expireDurations
  let receipts ← choices.mapM fun choice => do
    if let .delve r := choice then
      let arrived ← after.cards[r.slot]?
      guard (arrived.generation == r.next.generation)
      return PaidManaSubstitution.mk choice (after.publicSuccessor? r)
    return PaidManaSubstitution.mk choice none
  let arrivals := receipts.filterMap fun receipt => receipt.arrival.bind after.board.lookup
  let saved := old ++ arrivals
  let remembered := after.setPaymentObjects spell
    (saved ++ (after.paymentObjects spell).filter fun o => !(saved.any (·.ref == o.ref)))
  let noted := remembered.edit spell fun card =>
    {card with declaredCost := card.declaredCost.map fun locked => {locked with manaSubstitutions := receipts}}
  let observed := recordTaps book s noted tapped
  return (recordDepartures book board observed (exiled.map ManaSubstitution.object)).observeStateTriggers book

private def Object.manaSubstitutions (o : Object α) (p : Player) (keywords : List Keyword) : List ManaSubstitution :=
  (if keywords.contains .convoke && o.canTapForSpell p .creature then
    .convoke o.ref :: o.values.face.colors.map (fun color => .convoke o.ref (some color)) else []) ++
  (if keywords.contains .improvise && o.canTapForSpell p .artifact then [.improvise o.ref] else []) ++
  (if keywords.contains .delve && o.canDelve p then [.delve o.ref] else [])

/-- Extra instances of a keyword do not offer extra ways to use an object. -/
theorem Object.manaSubstitutions_redundant (o : Object α) (p : Player) (keywords : List Keyword) :
    o.manaSubstitutions p keywords.eraseDups = o.manaSubstitutions p keywords := by
  simp [Object.manaSubstitutions, mem_eraseDups]

/-- Search choices on the actual board at the mana step of the payment.
Each source contributes at most one substitution to this component. -/
def findManaSubstitutions? (s : State α) (p : Player) (spell : Ref) (cost : Cost)
    (finish : List ManaSubstitution → Cost → Option β) : Option β := do
  let board := s.board
  let cast ← board.lookup spell
  let options := board.filterMap fun o =>
    let choices := o.manaSubstitutions p cast.values.face.keywords
    if choices.isEmpty then none else some choices
  (finish [] cost).orElse fun _ => search options cost []
where
  search (options : List (List ManaSubstitution)) (remaining : Cost) (used : List ManaSubstitution) : Option β :=
    match options with
    | [] => none
    | choices :: rest => (choices.findSome? fun choice => do
        let left ← remaining.substitute? choice
        let paid := choice :: used
        (finish paid.reverse left).orElse fun _ => search rest left paid).orElse fun _ =>
      search rest remaining used

end Qedh
