import Qedh.Rules.CR109Objects
import Qedh.Rules.CR119Life

namespace Qedh

/-- CR 120.1–2. Last known characteristics can identify a source that left its zone. -/
structure DamageEvent (α : Type) where
  source : Ref
  characteristics : Option (Object α)
  target : Target
  amount : Nat
  combat : Bool := false
  deriving DecidableEq, Repr

def DamageEvent.receipt (e : DamageEvent α) : DamageReceipt :=
  ⟨⟨e.source,e.target,e.amount⟩,e.combat,e.characteristics.bind (·.values.controller)⟩

def DamageEvent.hasKeyword (e : DamageEvent α) (k : Keyword) : Bool :=
  e.characteristics.any (·.values.face.keywords.contains k)

def Target.canReceiveDamage (board : Board α) : Target → Bool
  | .player _ => true
  | .ability _ => false
  | .object r => (board.lookup r).any Object.canReceiveDamage

def Object.creatureDamageThreshold? (o : Object α) (deathtouch : Bool) : Option Nat := do
  let stats ← o.creatureStats
  let remaining := stats.toughness.toNat - o.card.damage
  return if deathtouch then min 1 remaining else remaining

/-- CR 120.4a/10. For a permanent with several card types, the lowest
threshold gives the greatest excess. Indestructible does not change it. -/
def Object.damageThreshold? (o : Object α) (deathtouch : Bool) : Option Nat := Id.run do
  let mut thresholds := (o.creatureDamageThreshold? deathtouch).toList
  if let some loyalty := o.counterCharacteristic? .loyalty then thresholds := loyalty :: thresholds
  if let some defense := o.counterCharacteristic? .defense then thresholds := defense :: thresholds
  return thresholds.min?

/-- CR 120.4a. Split the originating effect's assignment before applying
damage modifiers. Simultaneous damage from other sources can already be lethal.
A deathtouch source must contribute a point to make its own deathtouch count. -/
def redirectExcess (board : Board α) (primary : DamageEvent α) (others : List (DamageEvent α))
    (destination : Target) : List (DamageEvent α) := Id.run do
  let unchanged := primary :: others
  let .object r := primary.target | return unchanged
  let some o := board.lookup r | return unchanged
  if o.zone != .battlefield || destination == primary.target || !destination.canReceiveDamage board then return unchanged
  let same := others.filter fun e => e.target == primary.target && e.amount > 0
  let some threshold := o.damageThreshold? (same.any (·.hasKeyword .deathtouch)) | return unchanged
  let needed := threshold - (same.map DamageEvent.amount).sum
  let keep := if primary.hasKeyword .deathtouch && o.creatureStats.isSome then min 1 needed else needed
  let excess := primary.amount - keep
  if excess == 0 then return unchanged
  return {primary with amount := keep} :: {primary with target := destination, amount := excess} :: others

/-- CR 701.10g. A damage multiplier replaces the amount of the matching
source's proposed damage while preserving its source, recipient and combat status. -/
def DamageMultiplier.matches (rule : DamageMultiplier) (board : Board α) (controller : Player)
    (e : DamageEvent α) : Bool :=
  (rule.sources == .any || e.characteristics.any (fun src => src.values.controller == some controller)) &&
  (rule.sourceFilter == .any || e.characteristics.any (rule.sourceFilter.matches board))

def DamageMultiplier.replaceAmount (rule : DamageMultiplier) (board : Board α) (controller : Player)
    (e : DamageEvent α) (amount : Nat) : Nat :=
  if rule.matches board controller e then amount * rule.factor else amount

theorem DamageMultiplier.double_damage (rule : DamageMultiplier) (b : Board α) (p : Player)
    (e : DamageEvent α) (n : Nat) (twice : rule.factor = 2) :
    rule.replaceAmount b p e n = if rule.matches b p e then n + n else n := by
  simp [replaceAmount, twice, Nat.mul_two]

/-- CR 120.4b, 615.12. Apply each multiplicative occurrence once and
combine whole-event prevention with prohibitions on prevention. These
operations have a unique final amount in either application order. -/
private def modifyDamage [DecidableEq α] (book : Rulebook α) (board : Board α) (event : DamageEvent α)
    (active : List ActiveDamageRule) : Nat × Bool := Id.run do
  if event.amount == 0 then return (0,false)
  let mut amount := event.amount
  let mut applicable := active.filterMap fun effect =>
    let sourceOK := effect.chosen.isNone || effect.chosen == some (.object event.source) || effect.permanent == some event.source
    if sourceOK && effect.rule.pattern.accepts board effect.origin effect.controller event.receipt event.characteristics
    then some effect.rule.kind else none
  for o in board do
    for a in o.values.face.abilities do
      let some (.staticRules rules) := o.activeText? book a | continue
      for rule in rules.damageRules do
        if rule.pattern.accepts board o.ref o.controllerOrOwner event.receipt event.characteristics then
          applicable := rule.kind :: applicable
      for rule in rules.damageMultipliers do
        amount := rule.replaceAmount board o.controllerOrOwner event amount
  let unpreventable := applicable.contains .cannotPrevent
  let otherPrevention := applicable.contains .prevent && !unpreventable
  let shield := match event.target with
    | .object r => (board.lookup r).any (fun o => o.zone == .battlefield && o.card.counters.contains .shield)
    | _ => false
  let useShield := amount > 0 && shield && !otherPrevention
  return (if otherPrevention || (useShield && !unpreventable) then 0 else amount,useShield)

def replacedDamage [DecidableEq α] (book : Rulebook α) (board : Board α) (event : DamageEvent α)
    (active : List ActiveDamageRule := []) : Nat := (modifyDamage book board event active).1

/-- A batch contains the simultaneous positive damage after replacement
and prevention. Its results and trigger occurrences can be inspected separately. -/
structure DamageBatch (α : Type) where
  before : Board α
  dealt : List (DamageEvent α)
  shieldsUsed : List Ref
  positive : dealt.all (fun e => e.amount > 0) = true
  deriving DecidableEq, Repr

/-- Repeated portions of one simultaneous assignment to the same recipient
are one damage event from that source. In particular toxic applies once. -/
def DamageEvent.coalesce (events : List (DamageEvent α)) : List (DamageEvent α) :=
  let key := fun (e : DamageEvent α) => (e.source,e.target,e.combat)
  (events.map key).eraseDups.filterMap fun k => do
    let same := events.filter (fun e => key e == k)
    let first ← same.head?
    return {first with amount := (same.map DamageEvent.amount).sum}

def prepareDamage [DecidableEq α] (book : Rulebook α) (s : State α) (events : List (DamageEvent α)) : DamageBatch α :=
  let board := s.board
  let eligible := events.filter fun e => e.amount > 0 && e.target.canReceiveDamage board
  let changed := (DamageEvent.coalesce eligible).map fun e =>
    let (amount, shield) := modifyDamage book board e s.damageRules
    ({e with amount}, if shield then (match e.target with | .object r => some r | _ => none) else none)
  let modified := changed.map Prod.fst
  ⟨board, modified.filter (fun e => e.amount > 0), (changed.filterMap Prod.snd).eraseDups,
    List.all_eq_true.mpr (fun _ h => (List.mem_filter.mp h).2)⟩

inductive DamageResult
  | gain (source : Ref) (player : Player) (amount : Nat)
  | loss (player : Player) (sources : List (Ref × Nat))
  | givePoison (source : Ref) (controller : Option Player) (player : Player) (amount : Nat)
  | putMinusCounters (source : Ref) (controller : Option Player) (recipient : Ref) (amount : Nat)
  | mark (recipient : Ref) (amount : Nat)
  | removeCounters (recipient : Ref) (kind : CounterKind) (amount : Nat)
  | dealtDeathtouch (recipient : Ref)
  deriving DecidableEq, Repr

/-- CR 120.3b–e/g/h. A single permanent can receive several consequences. -/
def DamageEvent.recipientResults (e : DamageEvent α) (board : Board α) : List DamageResult := Id.run do
  if e.amount == 0 || !e.target.canReceiveDamage board then return []
  let ctrl := e.characteristics.bind (·.values.controller)
  let infect := e.hasKeyword .infect
  match e.target with
  | .ability _ => return []
  | .player p =>
    let toxic := if e.combat && e.characteristics.any (·.values.face.types.contains .creature) then
      ((e.characteristics.map (·.values.face.keywords)).getD []).filterMap (fun | .toxic k => some k | _ => none)
      else []
    let poison := toxic.sum + (if infect then e.amount else 0)
    return if poison == 0 then [] else [.givePoison e.source ctrl p poison]
  | .object r =>
    let some o := board.lookup r | return []
    let types := o.values.face.types
    let mut results := []
    if types.contains .creature then
      results := [if infect || e.hasKeyword .wither then .putMinusCounters e.source ctrl r e.amount else .mark r e.amount]
    if types.contains .planeswalker then results := .removeCounters r .loyalty e.amount :: results
    if types.contains .battle then results := .removeCounters r .defense e.amount :: results
    if e.hasKeyword .deathtouch then results := .dealtDeathtouch r :: results
    return results

/-- CR 120.3a/f. Each lifelink source causes one gain per recipient of life.
Simultaneous ordinary damage causes one loss for each damaged player. -/
def DamageBatch.results (batch : DamageBatch α) : List DamageResult := Id.run do
  let board := batch.before
  let gains := batch.dealt.filterMap fun e => do
    let src ← e.characteristics
    guard (e.hasKeyword .lifelink)
    return ((e.source,src.controllerOrOwner),e.amount)
  let lifeGains := (gains.map Prod.fst).eraseDups.map fun key =>
    DamageResult.gain key.1 key.2 ((gains.filter (·.1 == key)).map Prod.snd).sum
  let losses := [Player.one,.two].filterMap fun p => do
    let sources := batch.dealt.filterMap fun e =>
      if e.target == .player p && !e.hasKeyword .infect then some (e.source,e.amount) else none
    guard (!sources.isEmpty)
    return DamageResult.loss p sources
  return lifeGains ++ losses ++ batch.dealt.flatMap (·.recipientResults board)

def DamageResult.counterRequest? (byEffect : Bool) : DamageResult → Option CounterRequest
  | .givePoison _ who p n => some ⟨.player p,.poison,n,who,byEffect⟩
  | .putMinusCounters _ who r n => some ⟨.object r,.minusOne,n,who,byEffect⟩
  | .removeCounters r k n => some ⟨.object r,k,-(n : Int),none,byEffect⟩
  | _ => none

private def DamageResult.applyOther [DecidableEq α] (book : Rulebook α) (board : Board α) (s : State α) : DamageResult → State α
  | .gain source p n => changeLifeOn book board s source p n
  | .loss p sources => loseLifeOn book board s p (sources.map Prod.snd).sum (.damage sources)
  | .mark r n => s.edit r fun c => {c with damage := c.damage + n}
  | .dealtDeathtouch r => {s with deathtouchDamage := s.deathtouchDamage.insert r}
  | _ => s

def DamageResult.apply [DecidableEq α] (book : Rulebook α) (board : Board α) (s : State α)
    (result : DamageResult) (byEffect := true) : State α :=
  match result.counterRequest? byEffect with
  | some req => changeCounterBatch book board s [req]
  | none => result.applyOther book board s

/-- CR 120.10. Each recipient has one excess total for the whole simultaneous
event, measured against its characteristics before that damage. -/
def DamageBatch.excessEvents (batch : DamageBatch α) : List GameEvent :=
  let board := batch.before
  let recipients := (batch.dealt.filterMap (fun e => match e.target with | .object r => some r | _ => none)).eraseDups
  recipients.filterMap fun r => do
    let o ← board.lookup r
    let hits := batch.dealt.filter (·.target == .object r)
    let threshold ← o.damageThreshold? (hits.any (·.hasKeyword .deathtouch))
    let excess := (hits.map DamageEvent.amount).sum - threshold
    guard (excess > 0)
    return .excessDamageDealt r excess (hits.map DamageEvent.receipt)

/-- CR 120.4b–d. Capture damage triggers, apply the results as one event,
then check for excess damage. No priority or SBA checkpoint intervenes. -/
def dealDamage [DecidableEq α] (book : Rulebook α) (s : State α) (events : List (DamageEvent α)) : State α := Id.run do
  let batch := prepareDamage book s events
  let board := batch.before
  let shields := batch.shieldsUsed.map fun r => CounterRequest.mk (.object r) .shield (-1) none true
  if batch.dealt.isEmpty then return changeCounterBatch book board s shields
  let sources := batch.dealt.filterMap DamageEvent.characteristics
  let captured := recordEventOn book board s (.damageDealt (batch.dealt.map DamageEvent.receipt)) sources
  let marked := batch.results.foldl (fun st result => result.applyOther book board st) captured
  let counters := batch.dealt.flatMap fun e => (e.recipientResults board).filterMap (DamageResult.counterRequest? !e.combat)
  let next := changeCounterBatch book board marked (shields ++ counters)
  let excess := batch.excessEvents
  if excess.isEmpty then return next
  let after := next.board
  return recordEventBatchOn book after next excess sources

end Qedh
