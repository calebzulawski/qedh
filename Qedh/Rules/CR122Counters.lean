import Qedh.Rules.CR400Zones
import Qedh.Rules.CR702Sunburst
import Qedh.Rules.CR715Sagas

namespace Qedh

/-- A positive delta places counters. A negative delta removes counters.
The player placing counters can differ from the object's controller. -/
structure CounterRequest where
  holder : CounterHolder
  kind : CounterKind
  delta : Int
  actor : Option Player
  byEffect : Bool := true
  deriving DecidableEq, Repr

def CounterDomain.includesFor (domain : CounterDomain) (b : Board α) (source : Object α) (controller : Player) : CounterHolder → Bool
  | .player p => match domain with | .players who => who.includes controller p | _ => false
  | .object r => match domain with
    | .thisObject => r == source.ref
    | .objects f who => (b.lookup r).any fun o => f.matches b o &&
        (who == .everyone || o.values.controller.any (who.includes controller))
    | _ => false

def CounterDomain.includes (domain : CounterDomain) (b : Board α) (source : Object α) :=
  domain.includesFor b source source.controllerOrOwner

/-- CR 603.10, 704.8. The observer is on the post-event board. A counter
holder that left in the batch is identified by its pre-event incarnation. -/
def CounterDomain.observes (domain : CounterDomain) (after before : Board α) (source : Object α)
    (controller : Player) (holder : CounterHolder) : Bool :=
  let view := match holder with
    | .object r => if (after.lookup r).isNone then before else after
    | .player _ => after
  domain.includesFor view source controller holder

theorem CounterDomain.departed_holder (domain : CounterDomain) (after before : Board α)
    (source : Object α) (p : Player) (r : Ref) (left : after.lookup r = none) :
    domain.observes after before source p (.object r) = domain.includesFor before source p (.object r) := by
  simp [observes,left]

def CounterChange.matches (test : CounterChange) (e : CounterReceipt) : Bool :=
  match test with
  | .placed => e.before < e.after
  | .removed => e.after < e.before
  | .lastRemoved => e.before > 0 && e.after == 0
  | .reaches n => e.before < n && n ≤ e.after

theorem CounterChange.reaches_iff (e : CounterReceipt) (n : Nat) :
    (CounterChange.reaches n).matches e = true ↔ e.before < n ∧ n ≤ e.after := by simp [CounterChange.matches]

def State.countersAt? (s : State α) : CounterHolder → Option (List CounterKind)
  | .player p => some (s.playerCounters p)
  | .object r => do
    let card ← s.cards[r.slot]?
    guard (!card.ceased && card.generation == r.generation)
    return card.counters

/-- A permanent-or-player choice consults the live board. It can require an
existing counter without treating the recipient as a target. -/
def State.holderEligible (s : State α) (board : Board α) (requiresCounters : Bool) : CounterHolder → Bool
  | .player p => !requiresCounters || !(s.playerCounters p).isEmpty
  | .object r => (board.lookup r).any fun object =>
      object.zone == .battlefield && (!requiresCounters || !object.card.counters.isEmpty)

def Object.counterLimit? (o : Object α) (kind : CounterKind) : Option Nat :=
  (o.values.face.abilities.filterMap fun
    | .counterLimit k n => if k == kind then some n else none
    | _ => none).min?

def State.poisoned (s : State α) (p : Player) : Bool := (s.playerCounters p).contains .poison

def CounterRequest.actual [DecidableEq α] (request : CounterRequest) (book : Rulebook α)
    (board : Board α) (before : Nat) (prior : Option (Board α) := none) : Int := Id.run do
  let mut amount := request.delta
  if amount == 0 then return 0
  let entering := match prior, request.holder with
    | some b, .object r => if (b.lookup r).isNone then (board.lookup r).toList else []
    | _, _ => []
  for o in prior.getD board ++ entering do
    for a in o.values.face.abilities do
      let some (.staticRules rules) := o.activeText? book a | continue
      for rule in rules.counterRules do
        if (!entering.any (·.ref == o.ref) || rule.domain == .thisObject) &&
            (!rule.effectsOnly || request.byEffect) && rule.kind.all (· == request.kind) &&
            rule.domain.includes board o request.holder then
          match rule.action with
          | .forbidPlacement => if amount > 0 then return 0
          | .forbidRemoval => if amount < 0 then return 0
          | .multiplyPlacement factor => if amount > 0 then amount := amount * factor
  if amount < 0 then return -(min before amount.natAbs : Int)
  if let .object r := request.holder then
    if let some limit := (board.lookup r).bind (·.counterLimit? request.kind) then
      amount := min amount (limit - before : Nat)
  return amount

def CounterRequest.apply [DecidableEq α] (request : CounterRequest) (book : Rulebook α)
    (board : Board α) (s : State α) (timestamp : Nat) (prior : Option (Board α) := none) : State α × Option CounterReceipt := Id.run do
  let some counters := s.countersAt? request.holder | return (s,none)
  let before := counters.count request.kind
  let actual := request.actual book board before prior
  if actual == 0 then return (s,none)
  let after := ((before : Int) + actual).toNat
  let next := match request.holder with
    | .object r => s.edit r fun c =>
      let changed := c.changeCounters request.kind actual
      let other := c.counterStamps.filter (·.1 != request.kind)
      let stamps := if actual > 0 then (request.kind,timestamp) :: other
        else if after == 0 then other else c.counterStamps
      {changed with counterStamps := stamps}
    | .player p =>
      let remaining := if actual > 0 then List.replicate actual.toNat request.kind ++ counters
        else (List.replicate actual.natAbs request.kind).foldl List.erase counters
      {s with playerCounters := s.playerCounters.set p remaining}
  return (next,some ⟨request.holder,request.kind,before,after,request.actor⟩)

/-- Plan a transfer against a single board. Each kind requires both a live
source and an eligible destination. Placement replacements can change the
quantity actually placed independently of the quantity removed. -/
def moveCounterRequests [DecidableEq α] (book : Rulebook α) (s : State α) (board : Board α)
    (actor : Player) (src dst : Ref) (which : CounterSelection) : List CounterRequest := Id.run do
  if src == dst then return []
  let some counters := s.countersAt? (.object src) | return []
  let some dest := s.countersAt? (.object dst) | return []
  let selected := which.select counters
  return selected.eraseDups.flatMap fun kind => Id.run do
    let available := selected.count kind
    let limit := (board.lookup dst).bind (·.counterLimit? kind)
    let n := limit.elim available (fun cap => min available (cap - dest.count kind))
    let remove : CounterRequest := ⟨.object src,kind,-(n : Int),some actor,true⟩
    let put : CounterRequest := ⟨.object dst,kind,n,some actor,true⟩
    if remove.actual book board (counters.count kind) == 0 || put.actual book board (dest.count kind) == 0 then return []
    return [remove,put]

theorem move_to_self [DecidableEq α] (book : Rulebook α) (s : State α) (b : Board α) (p : Player)
    (r : Ref) (k : CounterSelection) : moveCounterRequests book s b p r r k = [] := by simp [moveCounterRequests]

def counterRequestsFrom (actor : Player) (dst : Ref) (counters : List CounterKind)
    (selection : CounterSelection) : List CounterRequest :=
  let selected := selection.select counters
  selected.eraseDups.map fun k => ⟨.object dst,k,selected.count k,some actor,true⟩

/-- CR 702.54a–b. Fixed quantities need a positive total. A variable
quantity uses all the actual damage dealt to the specified players this turn. -/
def DamageEntryCounters.entryCounters (rule : DamageEntryCounters) (damage : PerPlayer Nat)
    (controller : Player) : EntryCounters :=
  let total := ([Player.one,.two].filter (rule.damaged.includes controller) |>.map damage.get).sum
  let amount := match rule.quantity with
    | .fixedIfDamaged n => if total > 0 then n else 0
    | .damageReceived => total
  ⟨rule.kind,.fixed amount,.controller⟩

def Object.entryCounters [DecidableEq α] (o : Object α) (book : Rulebook α)
    (sunburstKind : Unit → Option CounterKind := fun () => none)
    (damage : PerPlayer Nat := .both 0) : List CounterRequest := Id.run do
  let some p := o.values.controller | return []
  let f := o.values.face
  let printed := f.abilities.flatMap fun a => match o.activeText? book a .battlefield with
    | some (.staticRules rules) => rules.entersWith ++ (rules.entersWithDamage.map (·.entryCounters damage p)) ++
        (if rules.sunburst then (sunburstKind ()).toList.map (⟨·,.colorsSpentToCast,.controller⟩) else [])
    | _ => []
  let lore := o.intrinsicLore
  let counters := if lore == 0 then printed else printed ++ [⟨.lore,.fixed lore,.controller⟩]
  return counters.filterMap fun e => do
    let count := e.count.eval o
    guard (count > 0)
    let who := match e.placer with
      | .controller => p | .owner => o.card.owner | .opponentOfController => p.opponent | .specified seat => seat
    return ⟨.object o.ref,e.kind,count,some who,true⟩

private theorem count_after_erases (cs : List CounterKind) (removed counted : CounterKind) (n : Nat) :
    ((List.replicate n removed).foldl List.erase cs).count counted =
      if counted = removed then cs.count counted - n else cs.count counted := by
  induction n generalizing cs with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.foldl_cons, ih]
    by_cases eq : counted = removed
    · subst counted
      simp
      omega
    · simp [eq, List.count_erase_of_ne eq]

theorem Card.count_after_removal (c : Card α) (removed counted : CounterKind) (n : Nat) :
    (c.changeCounters removed (-(n : Int))).counters.count counted =
      if counted = removed then c.counters.count counted - n else c.counters.count counted := by
  cases n with
  | zero => simp [Card.changeCounters]
  | succ n =>
    have neg : ¬ (-(↑(n+1) : Int) ≥ 0) := by omega
    simp only [Card.changeCounters, if_neg neg, Int.neg_neg, Int.toNat_natCast, count_after_erases]
    by_cases eq : counted = removed
    · subst counted
      simp
      omega
    · simp [eq]

theorem Card.cancel_opposing_counters (c : Card α) :
    let plus := c.counters.count .plusOne
    let minus := c.counters.count .minusOne
    let n := min plus minus
    let t := (c.changeCounters .plusOne (-(n : Int))).changeCounters .minusOne (-(n : Int))
    t.counters.count .plusOne = plus - minus ∧ t.counters.count .minusOne = minus - plus := by
  simp [Card.count_after_removal]
  omega

theorem Card.remove_excess_to_cap (c : Card α) (kind : CounterKind) (cap : Nat) :
    let n := c.counters.count kind
    (c.changeCounters kind (-((n - cap : Nat) : Int))).counters.count kind = min n cap := by
  simp [Card.count_after_removal]
  omega

theorem counters_cease (c : Card α) (place : Place) (pos : Nat) :
    (c.enter place pos).counters = [] := rfl

end Qedh
