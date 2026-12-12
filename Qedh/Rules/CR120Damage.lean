import Qedh.Rules.CR109Objects
import Qedh.Rules.CR702Protection
import Qedh.Rules.CR119Life
import Qedh.Rules.CR616Replacements
import Qedh.Rules.CR702Toxic

namespace Qedh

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

private def DamageRuleKind.isRedirect : DamageRuleKind → Bool
  | .redirect .. => true
  | _ => false

private def DamageRedirection.target? (destination : DamageRedirection) (board : Board α)
    (origin : Ref) (controller : Player) : Option Target :=
  match destination with
  | .source => some (.object origin)
  | .controller => some (.player controller)
  | .attachedPermanent => ((board.lookup origin).bind (·.card.attachedTo)).map Target.object
  | .fixed target => some target

private structure ApplicableDamageRule where
  id : DamageEffectId
  origin : Ref
  controller : Player
  kind : DamageRuleKind

private def ApplicableDamageRule.modification (rule : ApplicableDamageRule) (board : Board α) (hit : DamageEvent α)
    (unpreventable cannotRedirect : Bool) : Option DamageModification := do
  match rule.kind with
  | .cannotPrevent | .cannotRedirect => none
  | .prevent => if unpreventable then none else some .prevent
  | .preventWith afterwards => some (.preventWith afterwards)
  | .preventFixed n => if !unpreventable && n > 0 then some (.preventFixed n) else none
  | .preventUpTo n => if !unpreventable && n > 0 then some (.spendPrevention n) else none
  | .increase n => if n > 0 then some (.increase n) else none
  | .redirect destination remaining => do
    guard (!cannotRedirect && remaining.all (· > 0))
    let target ← destination.target? board rule.origin rule.controller
    guard (hit.target != target && target.canReceiveDamage board)
    return .redirect target remaining

private def ActiveDamageRule.matches (rule : ActiveDamageRule) (board : Board α) (hit : DamageEvent α) : Bool :=
  (rule.chosen.isNone || rule.chosen == some (.object hit.source) || rule.permanent == some hit.source) &&
    rule.recipient.all (· == hit.target) &&
    rule.rule.pattern.accepts board rule.origin rule.controller hit.receipt hit.characteristics

private def Board.staticDamageRules [DecidableEq α] (board : Board α) (book : Rulebook α)
    (active : List PlayerProtection) : List StaticDamageRule :=
  let objects := board.flatMap fun o =>
    let rules := o.values.face.abilities.zipIdx.flatMap fun (ability,i) => Id.run do
      let some (.staticRules rules) := o.activeText? book ability | return []
      return (rules.damageRules.zipIdx.map fun (rule,j) => StaticDamageRule.rule ⟨o.ref,i,j⟩ o.controllerOrOwner rule) ++
        (rules.damageMultipliers.zipIdx.map fun (rule,j) => .multiplier ⟨o.ref,i,j⟩ o.controllerOrOwner rule)
    let qualities := o.protections.eraseDupsBy fun (_,a,_) (_,b,_) => a == b
    rules ++ qualities.zipIdx.map fun ((i,q,_),j) =>
      .protection (.staticRule ⟨o.ref,i,j⟩) o.ref o.controllerOrOwner (.object o.ref) q
  let players := (board.playerProtectionGrants active).eraseDupsBy
    (fun a b => a.player == b.player && a.quality == b.quality)
  objects ++ players.zipIdx.map fun (r,i) =>
    .protection (.playerProtection i) r.source r.controller (.player r.player) r.quality

/-- CR 616.2. Match all saved declarations against the current recipient.
An earlier occurrence stays used after a packet changes recipients. -/
private def DamageEvent.packet (board : Board α) (staticRules : List StaticDamageRule)
    (active : List ActiveDamageRule) (hit : DamageEvent α) (used : List DamageEffectId := []) : Option (DamagePacket α) := do
  let (affected, shield) ← match hit.target with
    | .player p => some (p,[])
    | .object r => do
      let o ← board.lookup r
      let shield := if o.card.counters.contains .shield then
        [DamageOccurrence.mk (.shieldCounter r) .useShieldCounter] else []
      pure (o.controllerOrOwner,shield)
    | .ability _ => none
  let created := active.zipIdx.filterMap fun (effect,i) =>
    if effect.matches board hit then
      some (ApplicableDamageRule.mk (.created i) effect.origin effect.controller effect.rule.kind) else none
  let (rules,multipliers) := Id.run do
    let mut kinds : List ApplicableDamageRule := []
    let mut factors : List DamageOccurrence := []
    for entry in staticRules do
      match entry with
      | .rule id controller rule =>
        if rule.pattern.accepts board id.source controller hit.receipt hit.characteristics then
          kinds := ⟨.staticRule id,id.source,controller,rule.kind⟩ :: kinds
      | .multiplier id controller rule =>
        if rule.matches board controller hit then
          factors := ⟨.multiplier id,.multiply rule.factor⟩ :: factors
      | .protection id source controller recipient quality =>
        if recipient == hit.target && quality.matches hit.characteristics then
          kinds := ⟨id,source,controller,.prevent⟩ :: kinds
    return (kinds.reverse,factors.reverse)
  let applicable := created ++ rules
  let unpreventable := applicable.any (·.kind == .cannotPrevent)
  let cannotRedirect := applicable.any (·.kind == .cannotRedirect)
  let modifiers := applicable.filterMap fun rule =>
    (rule.modification board hit unpreventable cannotRedirect).map (DamageOccurrence.mk rule.id)
  return ⟨hit,affected,unpreventable,(modifiers ++ multipliers ++ shield).filter (!used.contains ·.id),used⟩

private structure DamageApplication (α : Type) where
  occurrence : DamageOccurrence
  members : List (Nat × DamagePacket α)
  selection : DamageSelection

private def DamageApplication.amount (a : DamageApplication α) : Nat :=
  (a.members.map (·.2.event.amount)).sum

private def DamageApplication.quota (a : DamageApplication α) : Option Nat :=
  match a.occurrence.modification with
  | .spendPrevention remaining => some remaining
  | .redirect _ remaining => remaining
  | _ => none

private def DamageApplication.offer (a : DamageApplication α) : DamageReplacementOption :=
  let allocation := a.quota.filter fun remaining => a.members.length > 1 && remaining < a.amount
  ⟨a.selection,a.members.map (fun (i,p) => (i,p.event.receipt)),allocation⟩

/-- CR 616.1. Each affected player supplies choices for their portion of the
batch. One shield counter covers the simultaneous damage to its permanent. -/
private def PendingDamage.applications (work : PendingDamage α) (active : Player) : List (DamageApplication α) :=
  let openPackets := work.packets.zipIdx.filter fun (p,_) => p.event.amount > 0 && !p.unused.isEmpty
  let chooser := if openPackets.any (·.1.affected == active) then active else active.opponent
  let packets := openPackets.filter (·.1.affected == chooser)
  packets.flatMap fun (packet,i) => packet.unused.filterMap fun occurrence => do
    let matching := fun (p : DamagePacket α) => p.unused.contains occurrence
    let grouped : Option (List (Nat × DamagePacket α) × Option Nat) := match occurrence.modification with
      | .spendPrevention _ | .useShieldCounter | .redirect _ (some _) =>
        some ((packets.filter (fun (p,_) => matching p)).map Prod.swap, none)
      | .prevent | .preventWith _ | .redirect _ none => some ((packets.filter fun (p,_) =>
          matching p && p.event.target == packet.event.target).map Prod.swap, some i)
      | _ => none
    let (members, anchor) := grouped.getD ([(i,packet)], some i)
    guard (members.head?.any (·.1 == i))
    return ⟨occurrence,members,⟨occurrence.id,anchor⟩⟩

private def DamageApplication.greedy (a : DamageApplication α) : List (Nat × Nat) := Id.run do
  let some n := a.quota | return []
  let mut left := n
  let mut used := []
  for (i,p) in a.members do
    let take := min left p.event.amount
    if take > 0 then used := (i,take) :: used
    left := left - take
  return used.reverse

private def DamageApplication.accepts (a : DamageApplication α) (shares : List (Nat × Nat)) : Bool :=
  match a.offer.allocation with
  | none => shares.isEmpty
  | some n => (shares.map Prod.fst).eraseDups == shares.map Prod.fst &&
    (shares.map Prod.snd).sum == n && shares.all (fun (i,share) =>
      share > 0 && a.members.any (fun (j,p) => i == j && share ≤ p.event.amount))

private def PendingDamage.refresh (work : PendingDamage α) (packet : DamagePacket α) : DamagePacket α :=
  (packet.event.packet work.before work.staticRules work.rules packet.used).getD packet

private def PendingDamage.sourceOf? (work : PendingDamage α) : DamageEffectId → Option (Ref × Player)
  | .created i => work.rules[i]?.map fun r => (r.origin,r.controller)
  | .staticRule id | .multiplier id => (work.before.lookup id.source).map fun o => (id.source,o.controllerOrOwner)
  | .shieldCounter r => (work.before.lookup r).map fun o => (r,o.controllerOrOwner)
  | id@(.playerProtection _) => work.staticRules.findSome? fun
    | .protection key source controller _ _ => if key == id then some (source,controller) else none
    | _ => none

private def DamageModification.isPrevention : DamageModification → Bool
  | .prevent | .preventWith _ | .preventFixed _ | .spendPrevention _ | .useShieldCounter => true
  | _ => false

/-- CR 614.5, 614.9, 615.7 and 615.12. Consume the chosen occurrence for
this event. A redirected portion keeps its original source and combat status. -/
private def PendingDamage.apply (work : PendingDamage α) (a : DamageApplication α)
    (shares : List (Nat × Nat)) : PendingDamage α :=
  let chosen := if a.offer.allocation.isNone then a.greedy else shares
  let portion := fun (i : Nat) (p : DamagePacket α) =>
    if a.quota.isNone then p.event.amount else (chosen.lookup i).getD 0
  let id := a.occurrence.id
  let change := a.occurrence.modification
  let mutPackets := work.packets.zipIdx.map fun (p,i) =>
    if !(a.members.any (·.1 == i)) then p else
    let amount := match change with
      | .multiply factor => p.event.amount * factor
      | .increase n => p.event.amount + n
      | .prevent | .preventWith _ | .useShieldCounter => if p.unpreventable then p.event.amount else 0
      | .preventFixed n => p.event.amount - n
      | .spendPrevention _ | .redirect .. => p.event.amount - portion i p
    {p with event.amount := amount, unused := p.unused.erase a.occurrence, used := id :: p.used}
  let descendants := match change with
    | .redirect target _ => a.members.filterMap fun (i,p) =>
      let amount := portion i p
      if amount == 0 then none else some {p with event := {p.event with target,amount}, used := id :: p.used}
    | _ => []
  let rules := match id, a.quota with
    | .created i, some remaining => work.rules.modify i fun rule =>
      let left := remaining - (chosen.map Prod.snd).sum
      let kind := match rule.rule.kind with
        | .redirect destination _ => .redirect destination (some left)
        | _ => .preventUpTo left
      {rule with rule.kind := kind}
    | _, _ => work.rules
  let shieldsUsed := match id with
    | .shieldCounter r => r :: work.shieldsUsed
    | _ => work.shieldsUsed
  let provider := work.sourceOf? id
  let prevented := if !change.isPrevention then [] else a.members.filterMap fun (i,p) => do
    let amended ← mutPackets[i]?
    let amount := p.event.amount - amended.event.amount
    guard (amount > 0)
    return {p.event.receipt with amount}
  let preventions := match provider, prevented with
    | some (source,_), _ :: _ => DamagePreventionReceipt.mk source prevented :: work.preventions
    | _, _ => work.preventions
  let preventionActions := match change, provider, a.members.head? with
    | .preventWith action, some (source,controller), some (_,first) =>
      let amount := (prevented.map (·.amount)).sum
      ⟨source,controller,first.event.target,amount,action⟩ :: work.preventionActions
    | _, _, _ => work.preventionActions
  let next := {work with packets := mutPackets ++ descendants, rules, shieldsUsed, preventionActions, preventions}
  match change with
  | .redirect .. => {next with packets := next.packets.map next.refresh}
  | _ => next

private def DamageApplication.redirects (a : DamageApplication α) : Bool :=
  match a.occurrence.modification with | .redirect .. => true | _ => false

private def DamageApplication.independent (a b : DamageApplication α) : Bool :=
  a.selection == b.selection || (!a.redirects && !b.redirects &&
    !(a.members.any fun (i,_) => b.members.any (·.1 == i)))

private def PendingDamage.fuel (work : PendingDamage α) : Nat :=
  let redirects := work.staticRules.countP (fun | .rule _ _ rule => rule.kind.isRedirect | _ => false) +
    work.rules.countP (·.rule.kind.isRedirect)
  if redirects == 0 then (work.packets.map (·.unused.length)).sum else
  -- Each redirection can split a packet in two. Every descendant has consumed
  -- that occurrence, so one packet can have at most 2^redirects descendants.
  work.packets.length * 2 ^ redirects * (work.staticRules.length + work.rules.length + work.before.length)

/-- CR 616.1f. After each application, obtain the options from the amended
packets. Independent mandatory effects need no allocation or ordering answer. -/
private def PendingDamage.advance (active : Player) (preview : Bool) : Nat → PendingDamage α → PendingDamage α
  | 0, work => work
  | n+1, work => Id.run do
    let options := work.applications active
    let chosen := if preview then options.head? else options.find? fun a =>
      a.offer.allocation.isNone && options.all a.independent
    let some a := chosen | return work
    let shares := if a.offer.allocation.isSome then a.greedy else []
    return advance active preview n (work.apply a shares)

private def PendingDamage.batch (work : PendingDamage α) : DamageBatch α :=
  let positive := (DamageEvent.coalesce ((work.packets.map (·.event)).filter (fun e => e.amount > 0))).filter (fun e => e.amount > 0)
  ⟨work.before,positive,work.shieldsUsed.reverse.eraseDups,
    List.all_eq_true.mpr (fun _ h => (List.mem_filter.mp h).2)⟩

private def planDamage [DecidableEq α] (book : Rulebook α) (board : Board α) (active : List ActiveDamageRule)
    (window : Window) (assignments : List (DamageEvent α)) (protection : List PlayerProtection := []) : PendingDamage α :=
  let eligible := assignments.filter fun e => e.amount > 0 && e.target.canReceiveDamage board
  let staticRules := if eligible.isEmpty then [] else board.staticDamageRules book protection
  {before := board, rules := active, staticRules, resumeWindow := window,
    packets := (DamageEvent.coalesce eligible).filterMap (fun e => e.packet board staticRules active)}

/-- Preview one legal ordering. Live damage uses the affected player's choices. -/
def prepareDamage [DecidableEq α] (book : Rulebook α) (s : State α) (events : List (DamageEvent α)) : DamageBatch α :=
  let proposed := planDamage book s.board s.damageRules s.window events s.playerProtections
  (PendingDamage.advance s.active true proposed.fuel proposed).batch

def replacedDamage [DecidableEq α] (book : Rulebook α) (board : Board α) (event : DamageEvent α)
    (active : List ActiveDamageRule := []) : Nat :=
  let proposed := planDamage book board active (.priority .one) [event]
  ((PendingDamage.advance .one true proposed.fuel proposed).batch.dealt.head?.map (·.amount)).getD 0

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
    let poison := e.toxicPoison + (if infect then e.amount else 0)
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

/-- CR 702.54 and 702.76. Positive damage remains relevant even when it
causes poison or the recipient can't lose life. Capture creature types now. -/
def DamageBatch.recordActivity (batch : DamageBatch α) (activity : TurnActivity) : TurnActivity :=
  batch.dealt.foldl (init := activity) fun facts hit => Id.run do
    let .player p := hit.target | return facts
    let received := facts.damageReceived.set p (facts.damageReceived p + hit.amount)
    let types := facts.combatDamageTypes
    let combatTypes := if !hit.combat then types else Id.run do
      let some source := hit.characteristics <|> batch.before.lookup hit.source | return types
      let some controller := source.values.controller | return types
      let dealt := source.values.face.subtypes.filter (fun t => t.family? == some .creature)
      let known := orderedBy (fun (a b : Subtype) => a.englishName ≤ b.englishName)
        (types controller ++ dealt).eraseDups
      return types.set controller known
    return {facts with damageReceived := received, combatDamageTypes := combatTypes}

private def PreventionAmount.value (amount : PreventionAmount) (prevented : Nat) : Nat :=
  match amount with
  | .prevented => prevented
  | .fixed n => n
  | .fixedIfPrevented n => if prevented > 0 then n else 0

/-- CR 615.5 and 614.16. Follow-up actions happen immediately after the
modified damage event. A counter placement here comes from an effect. -/
private def PendingPreventionAction.apply [DecidableEq α] (book : Rulebook α) (s : State α)
    (action : PendingPreventionAction) : State α :=
  match action.action with
  | .gainLife amount => changeLifeOn book s.board s action.source action.controller (amount.value action.amountPrevented)
  | .putCounters kind amount =>
    let holder := match action.recipient with
      | .object r => some (CounterHolder.object r)
      | .player p => some (.player p)
      | .ability _ => none
    match holder with
    | none => s
    | some h => changeCounterBatch book s.board s [⟨h,kind,amount.value action.amountPrevented,some action.controller,true⟩]

/-- CR 120.4b–d. Capture damage triggers, apply the results as one event,
then check for excess damage. No priority or SBA checkpoint intervenes. -/
private def DamageBatch.commit [DecidableEq α] (book : Rulebook α) (s : State α) (batch : DamageBatch α) : State α := Id.run do
  let board := batch.before
  let shields := batch.shieldsUsed.map fun r => CounterRequest.mk (.object r) .shield (-1) none true
  if batch.dealt.isEmpty then return changeCounterBatch book board s shields
  let sources := batch.dealt.filterMap DamageEvent.characteristics
  let noted := {s with turnActivity := batch.recordActivity s.turnActivity}
  let captured := recordEventOn book board noted (.damageDealt (batch.dealt.map DamageEvent.receipt)) sources
  let marked := batch.results.foldl (fun st result => result.applyOther book board st) captured
  let counters := batch.dealt.flatMap fun e => (e.recipientResults board).filterMap (DamageResult.counterRequest? !e.combat)
  let next := changeCounterBatch book board marked (shields ++ counters)
  let excess := batch.excessEvents
  if excess.isEmpty then return next
  let after := next.board
  return recordEventBatchOn book after next excess sources

private def commitDamage [DecidableEq α] (book : Rulebook α) (s : State α) (work : PendingDamage α) : State α :=
  let remaining := work.rules.filter fun r => match r.rule.kind with
    | .preventUpTo 0 | .redirect _ (some 0) => false
    | _ => true
  let ready := {s with damageChoice := none, damageRules := remaining, window := work.resumeWindow}
  let dealt := work.batch.commit book ready
  let observed := if work.preventions.isEmpty then dealt else
    let sources := work.packets.filterMap (·.event.characteristics)
    recordEventBatchOn book work.before dealt (work.preventions.reverse.map GameEvent.damagePrevented) sources
  work.preventionActions.reverse.foldl (PendingPreventionAction.apply book) observed

private def continueDamage [DecidableEq α] (book : Rulebook α) (s : State α) (proposed : PendingDamage α)
    (origin : Option (StackObject α)) : State α :=
  let work := PendingDamage.advance s.active false proposed.fuel proposed
  match (work.applications s.active).head? with
  | none => commitDamage book s work
  | some a =>
    let chooser := (a.members.head?.map (·.2.affected)).getD s.active
    let prompt := (s.resolutionPrompt.map fun prompt => {prompt with owner := chooser}) <|>
      origin.map (fun top => ⟨chooser,.damageReplacement,top,[]⟩)
    {s with damageChoice := some work, resolutionPrompt := prompt, window := .resolving}

def dealDamage [DecidableEq α] (book : Rulebook α) (s : State α) (events : List (DamageEvent α))
    (origin : Option (StackObject α) := none) : State α :=
  let proposed := planDamage book s.board s.damageRules s.window events s.playerProtections
  if proposed.packets.isEmpty then s else continueDamage book s proposed origin

def PendingDamage.offer? (work : PendingDamage α) (active : Player) : Option (Player × List DamageReplacementOption) := do
  let applications := work.applications active
  let chooser := (← (← applications.head?).members.head?).2.affected
  return (chooser,applications.map DamageApplication.offer)

def applyDamageReplacement? [DecidableEq α] (book : Rulebook α) (s : State α) (player : Player)
    (selection : DamageSelection) (shares : List (Nat × Nat)) : Option (State α) := do
  let work ← s.damageChoice
  let application ← (work.applications s.active).find? (·.selection == selection)
  guard (application.members.head?.any (·.2.affected == player) && application.accepts shares)
  return continueDamage book s (work.apply application shares) none

theorem dealDamage_zero [DecidableEq α] (book : Rulebook α) (s : State α) (hit : DamageEvent α) :
    dealDamage book s [{hit with amount := 0}] = s := by
  simp [dealDamage, planDamage, DamageEvent.coalesce]

theorem prepareDamage_erase_zero [DecidableEq α] (book : Rulebook α) (s : State α)
    (before after : List (DamageEvent α)) (hit : DamageEvent α) :
    prepareDamage book s (before ++ {hit with amount := 0} :: after) =
      prepareDamage book s (before ++ after) := by
  simp [prepareDamage,planDamage,List.filter_append]

end Qedh
