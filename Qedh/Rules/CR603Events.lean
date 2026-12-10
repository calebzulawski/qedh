import Qedh.Rules.CR607Linked
import Qedh.Rules.CR509BlockingEntry
import Qedh.Rules.CR701AttachmentRules
import Qedh.Rules.CR704World
import Qedh.Rules.CR614Entry
import Qedh.Rules.CR201Names
import Qedh.Rules.CR122Counters
import Qedh.Rules.CR107Numbers
import Qedh.Rules.CR700Deaths

namespace Qedh

def DamageObjectMatch.accepts (board : Board α) (origin : Ref) (controller : Player) (ref : Ref)
    (info : Option (Object α)) : DamageObjectMatch → Bool
  | .any => true
  | .thisObject => ref == origin
  | .matching condition who => info.any fun o => condition.matches board o &&
      (who == .everyone || o.values.controller.any (who.includes controller))

def DamageRecipientMatch.accepts (which : DamageRecipientMatch) (board : Board α) (origin : Ref)
    (controller : Player) (target : Target) : Bool :=
  match which, target with
  | .any, _ => true
  | .player who, .player p => who.includes controller p
  | .permanent matcher, .object r => matcher.accepts board origin controller r (board.lookup r)
  | _, _ => false

def DamagePattern.accepts (pattern : DamagePattern) (board : Board α) (origin : Ref) (controller : Player)
    (hit : DamageReceipt) (source : Option (Object α)) : Bool :=
  pattern.combat.all (· == hit.combat) && pattern.dealer.accepts board origin controller hit.source source &&
    pattern.recipient.accepts board origin controller hit.target

/-- One group per distinct key, preserving the input order within each group. -/
def groupsBy [DecidableEq κ] (items : List β) (key : β → κ) :=
  (items.map key).eraseDups.map fun k => items.filter (fun item => key item == k)

def AttackGrouping.groups (grouping : AttackGrouping) (attacks : List Attack) : List (List Attack) :=
  match grouping with
  | .perCreature => attacks.map ([·])
  | .perDefender => groupsBy attacks Attack.defender
  | .together => if attacks.isEmpty then [] else [attacks]

def AttackTrigger.matchingAttacks (pattern : AttackTrigger) (board : Board α) (observer : Object α)
    (controller : Player) (attacks : List Attack) : List Attack :=
  attacks.filter fun a =>
    pattern.creature.accepts board observer.ref controller a.attacker (board.lookup a.attacker) &&
    pattern.defender.accepts board observer.ref controller a.defender

/-- Filter the actual declaration before grouping. A creature that entered
attacking supplies no declaration. An attack on two defenders is one player
attacking, two defenders being attacked, and one attack per declared creature. -/
def AttackTrigger.events (pattern : AttackTrigger) (board : Board α) (observer : Object α)
    (p : Player) (attacks : List Attack) (controller := observer.controllerOrOwner) : List GameEvent :=
  if !pattern.player.includes controller p || (pattern.alone && attacks.length != 1) then [] else
    let selected := pattern.matchingAttacks board observer controller attacks
    (pattern.grouping.groups selected).map (.attackersDeclared p ·)

def DamageGrouping.events (grouping : DamageGrouping) (hits : List DamageReceipt) : List GameEvent :=
  (match grouping with
   | .bySource => groupsBy hits (·.source)
   | .byRecipient => groupsBy hits (·.target)
   | .byPair => groupsBy hits (fun h => (h.source,h.target))
   | .together => if hits.isEmpty then [] else [hits]).map GameEvent.damageDealt

private theorem groupsBy_subset [DecidableEq κ] {hits group : List β} (key : β → κ)
    (member : group ∈ groupsBy hits key) {h : β} (inside : h ∈ group) : h ∈ hits := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
  exact (List.mem_filter.mp inside).1

theorem AttackGrouping.only_input (g : AttackGrouping) {declared selected : List Attack}
    (occurs : selected ∈ g.groups declared) {a : Attack} (inside : a ∈ selected) : a ∈ declared := by
  cases g with
  | perCreature =>
    obtain ⟨original, member, rfl⟩ := List.mem_map.mp occurs
    simp_all
  | perDefender => exact groupsBy_subset _ occurs inside
  | together =>
    simp only [groups] at occurs
    split at occurs
    · simp at occurs
    · simp_all

/-- Every attack named by a trigger occurrence was actually declared, for
arbitrary boards, observers, grouping choices and declaration sizes. -/
theorem AttackTrigger.only_declared (pattern : AttackTrigger) (board : Board α) (observer : Object α)
    (p : Player) (declared selected : List Attack) (a : Attack)
    (occurs : GameEvent.attackersDeclared p selected ∈ pattern.events board observer p declared)
    (inside : a ∈ selected) : a ∈ declared := by
  simp only [events] at occurs
  split at occurs
  · simp at occurs
  · obtain ⟨group, member, equality⟩ := List.mem_map.mp occurs
    cases equality
    exact (List.mem_filter.mp (pattern.grouping.only_input member inside)).1

theorem DamageGrouping.only_input (g : DamageGrouping) {hits group : List DamageReceipt}
    (occurs : GameEvent.damageDealt group ∈ g.events hits) {h : DamageReceipt} (inside : h ∈ group) : h ∈ hits := by
  unfold events at occurs
  obtain ⟨selected,member,equal⟩ := List.mem_map.mp occurs
  cases equal
  cases g with
  | bySource => exact groupsBy_subset _ member inside
  | byRecipient => exact groupsBy_subset _ member inside
  | byPair => exact groupsBy_subset _ member inside
  | together =>
    simp only at member
    split at member
    · simp at member
    · simp_all

def BlockTrigger.accepts (pattern : BlockTrigger) (b : Board α) (observer : Object α) (fact : BlockEvent) (controller := observer.controllerOrOwner) : Bool :=
  let acceptsObject := fun (which : DamageObjectMatch) (r : Ref) =>
    which.accepts b observer.ref controller r (b.lookup r)
  pattern.kinds.contains fact.kind && acceptsObject pattern.creature fact.subject &&
    pattern.opponent.all (fun which => fact.opponent?.any (acceptsObject which)) &&
    pattern.defender.all (fun which => match fact with
      | .attacksUnblocked _ (some t) => which.accepts b observer.ref controller t
      | _ => false)

/-- CR 603.6/10. Use the post-entry board for entrants and the pre-exit board for deaths. -/
private def Trigger.matchesSingle (b : Board α) (source : Object α) (controller : Player) : Trigger → GameEvent → Bool
  | .blocking pattern, .blocking fact => pattern.accepts b source fact controller
  | .crews c v, .crews creature vehicle =>
    c.accepts b source.ref controller creature (b.lookup creature) &&
    v.accepts b source.ref controller vehicle (b.lookup vehicle)
  | .becomesCrewed v, .becameCrewed vehicle _ => v.accepts b source.ref controller vehicle (b.lookup vehicle)
  | .attachmentChanged expected which, .attachmentChanged actual ref _ =>
    expected == actual && which.accepts b source.ref controller ref (b.lookup ref)
  | .chaosEnsues, .chaosEnsued planes _ => planes.contains source.ref
  | .begins who when_, .stepBegan p step start _ => who.includes controller p && when_.matches step start
  | .numberedUpkeep n, .stepBegan _ .upkeep _ prior => n == prior + 1
  | .tappedForMana who f, .tappedForMana p r _ =>
    who.includes controller p && (b.lookup r).any (f.matches b)
  | .untaps f, .untapped r => (b.lookup r).any (f.matches b)
  | .scries who, .scried p .. => who.includes controller p
  | .searches who kind ownZone, .searched p zone =>
    who.includes controller p && zone.kind == kind && (!ownZone || zone.holder? == some p)
  | .shuffles who whose ownLibrary ownCause, .libraryShuffled e =>
    who.includes controller e.shuffler && whose.includes controller e.library &&
      (!ownLibrary || e.library == e.shuffler) && (!ownCause || e.causeController == e.shuffler)
  | .draws who ordinal, .cardDrawn p _ n => who.includes controller p && ordinal.all (· == n)
  | .losesLife who, .lostLife p _ _ => who.includes controller p
  | .gainsLife who, .gainedLife p _ _ => who.includes controller p
  | .castsEqual who castValue sourceValue, .spellCast p r =>
    who.includes controller p && (b.lookup r).any (fun spell => castValue.eval spell == sourceValue.eval source)
  | .reveals who f, .revealed p r | .casts who f, .spellCast p r | .createsToken who f, .tokenCreated p r =>
    who.includes controller p && (b.lookup r).any (f.matches b)
  | .putsSticker who condition kind, .stickerPlaced id subject placed _ =>
    who.includes controller id.owner && kind.all (· == placed) && (b.lookup subject).any (condition.matches b)
  | .sacrifices who permanent, .sacrificed p r .. =>
    who.includes controller p && permanent.accepts b source.ref controller r (b.lookup r)
  | .attachedPermanentLeaves test dest, .leftBattlefield r to _ =>
    source.card.attachedTo == some r && dest.all (· == to.kind) && (b.lookup r).any (test.matches b)
  | .selfLeaves dest test, .leftBattlefield r to _ =>
    source.ref == r && dest.all (· == to.kind) && test.matches b source
  | .leavesBattlefield condition dest, .leftBattlefield r to _ =>
    dest.all (· == to.kind) && (b.lookup r).any (condition.matches b)
  | .selfDies, .died r => source.ref == r
  | .dies condition, .died r => (b.lookup r).any (condition.matches b)
  | .selfEnters, .enteredBattlefield r => source.ref == r
  | .enters condition, .enteredBattlefield r => (b.lookup r).any (condition.matches b)
  | _, _ => false

private def StackFilter.observes (which : StackFilter) (ctx : TargetContext α) (sources : Board α)
    (item : SpellOrAbilityInfo) (controller : Player) : Bool :=
  let spell := match item.subject with
    | .spell r => sources.lookup r <|> ctx.board.lookup r
    | _ => none
  which.matchesEvent ctx item spell (some controller)

/-- CR 603.10a. Select cards on the pre-event board before counting the
occurrences. Each occurrence carries exactly the cards it matched. -/
def GraveyardDepartureTrigger.events (pattern : GraveyardDepartureTrigger) (before : Board α)
    (controller : Player) (cards : List GraveyardDeparture) : List GameEvent :=
  let matching := cards.filter fun c => pattern.owner.includes controller c.owner &&
    pattern.destination.all (· == c.destination.kind) && (before.lookup c.card).any (pattern.card.matches before)
  (pattern.grouping.groups matching).map GameEvent.cardsLeftGraveyards

/-- CR 120.8–10, 603.2c. Preserve just the damage named by each occurrence.
A source that left its zone can supply last known characteristics. -/
def Trigger.occurrences (board : Board α) (observer : Object α) (condition : Trigger)
    (event : GameEvent) (sources : Board α := []) (step : Option TurnStep := none)
    (abilities : List (StackedAbility α) := []) (controller := observer.controllerOrOwner) : List GameEvent :=
  match condition, event with
  | .attachedPlayerEvent inner, _ =>
    match observer.card.attachment.map Attachment.target with
    | some (.player attached) =>
      (inner.occurrences board observer event sources step abilities controller).filter
        (fun occurrence => occurrence.player? == some attached)
    | _ => []
  | .either first second, _ =>
    let left := first.occurrences board observer event sources step abilities controller
    let right := second.occurrences board observer event sources step abilities controller
    -- One occurrence can satisfy both descriptions. Preserve repeated actual
    -- occurrences and count each match shared by the two descriptions once.
    left ++ left.foldl List.erase right
  | .mills who grouping, .cardsMilled p cards =>
    if who.includes controller p then (grouping.groups cards).map (GameEvent.cardsMilled p) else []
  | .otherObject inner, .cardsMilled p cards =>
    inner.occurrences board observer (.cardsMilled p (cards.filter (·.card != observer.ref)))
      sources step abilities controller
  | .discards who grouping, .cardsDiscarded p cards =>
    if who.includes controller p then (grouping.groups cards).map (GameEvent.cardsDiscarded p) else []
  | .otherObject inner, .cardsDiscarded p cards =>
    inner.occurrences board observer (.cardsDiscarded p (cards.filter (·.card != observer.ref)))
      sources step abilities controller
  | .otherObject inner, .cardsLeftGraveyards cards =>
    inner.occurrences board observer (.cardsLeftGraveyards (cards.filter (·.card != observer.ref)))
      sources step abilities controller
  | .otherObject inner, _ =>
    (inner.occurrences board observer event sources step abilities controller).filter fun occurrence =>
      occurrence.subject?.any (· != observer.ref)
  | .duringStep wanted inner, _ =>
    if step.any (fun atStep => (TurnBoundary.step wanted).matches atStep) then
      inner.occurrences board observer event sources step abilities controller else []
  | .resolves which item, .resolved fact =>
    if item.all (fun id => fact.subject.stackId? == some id) &&
        which.observes {board, abilities} sources fact controller then [event] else []
  | .leavesGraveyard pattern, .cardsLeftGraveyards cards => pattern.events board controller cards
  | .counters domain kind change, .countersChanged e =>
    if domain.observes board sources observer controller e.holder && kind.all (· == e.kind) && change.matches e
    then [event] else []
  | .spellCountered which byEffect, .spellCountered fact =>
    let ctx : TargetContext _ := {board, abilities}
    if which.observes ctx sources fact.item controller &&
        byEffect.all (fun cause => fact.cause.any (fun item => cause.observes ctx sources item controller))
    then [event] else []
  | _, .sacrificed _ r dest marks =>
    -- A sacrifice is one departure. Existing exit and death triggers keep the
    -- occurrence their own condition describes, including the original counters.
    let related := [event, .leftBattlefield r dest marks] ++
      (if Zone.battlefield.diesTo dest then [.died r] else [])
    related.filter (condition.matchesSingle board observer controller)
  | .attacks pattern, .attackersDeclared p declared => pattern.events board observer p declared controller
  | .damage pattern grouping, .damageDealt hits =>
    grouping.events (hits.filter fun hit => hit.amount > 0 && pattern.accepts board observer.ref controller hit
      (sources.lookup hit.source <|> board.lookup hit.source))
  | .excessDamage which, .excessDamageDealt r n _ =>
    if n > 0 && which.accepts board observer.ref controller r (board.lookup r) then [event] else []
  | _, _ => if condition.matchesSingle board observer controller event then [event] else []

/-- The historical condition in persist and undying is settled by the same
look-back board as the departure itself, including simultaneous zone changes. -/
theorem Trigger.returnUnlessMarked_occurrences (board : Board α) (source : Object α)
    (leaving : Ref) (to : Zone) (counters : List CounterKind) (kind : CounterKind) :
    (Trigger.selfLeaves (some .graveyard) (.neg (.hasCounter kind))).occurrences board source
      (.leftBattlefield leaving to counters) =
      (if source.ref == leaving && ZoneKind.graveyard == to.kind && !source.card.counters.contains kind
       then [.leftBattlefield leaving to counters] else []) := rfl

/-- CR 120.9. Every receipt visible to a triggered effect belongs to
the original batch and satisfies the trigger's own source/recipient filter. -/
theorem DamagePattern.receipt_matches (pattern : DamagePattern) (grouping : DamageGrouping)
    (board sources : Board α) (observer : Object α) (hits selected : List DamageReceipt)
    (occurs : GameEvent.damageDealt selected ∈
      (Trigger.damage pattern grouping).occurrences board observer (.damageDealt hits) sources)
    {hit : DamageReceipt} (member : hit ∈ selected) :
    hit ∈ hits ∧ pattern.accepts board observer.ref observer.controllerOrOwner hit
      (sources.lookup hit.source <|> board.lookup hit.source) = true := by
  change _ ∈ grouping.events (hits.filter fun h => h.amount > 0 &&
    pattern.accepts board observer.ref observer.controllerOrOwner h
      (sources.lookup h.source <|> board.lookup h.source)) at occurs
  obtain ⟨original, accepted⟩ := List.mem_filter.mp (grouping.only_input occurs member)
  exact ⟨original,(Bool.and_eq_true_iff.mp accepted).2⟩

def Trigger.matches (board : Board α) (observer : Object α) (condition : Trigger) (event : GameEvent)
    (step : Option TurnStep := none) : Bool :=
  !(condition.occurrences board observer event (step := step)).isEmpty

def RuleCondition.holds (s : State α) (origin : StackObject α) (targets : TargetBindings slots) :
    RuleCondition slots → Bool
  | .atLeast value minimum => decide (minimum.eval s origin targets ≤ value.eval s origin targets)
  | .matches object description => (object.live? s origin targets).any (description.matches s.board)
  | .both left right => left.holds s origin targets && right.holds s origin targets
  | .neg inner => !inner.holds s origin targets

/-- CR 603.4. Test the captured clause in the current position. The controller
and triggering event belong to the occurrence even after its source leaves. -/
def StackObject.interveningIfHolds (origin : StackObject α) (s : State α) : Bool :=
  match origin with
  | .spell _ => true
  | .ability entry => entry.ability.origin.interveningIf?.all fun condition =>
      condition.holds s origin ⟨[], rfl⟩

/-- A zone-change occurrence may already have lost its source or subject by
the time it is observed. Capture their information before testing its clause. -/
def AbilityInstance.captureTrigger? (a : AbilityInstance α) (source : Object α)
    (board : Board α) (s : State α) : Option (AbilityInstance α) :=
  let stillPresent := fun (r : Ref) => (s.cards[r.slot]?).any fun c => c.generation == r.generation && !c.ceased
  let a := if stillPresent source.ref then a else a.rememberSource source
  let a := match a.origin.subject? with
    | some r => if stillPresent r then a else a.rememberSubject board r
    | none => match a.origin with
      | .trigger _ (.cardsLeftGraveyards cards) _ => cards.foldl (fun saved c =>
        (board.lookup c.card).elim saved saved.rememberObject) a
      | _ => a
  (some a).filter fun captured => (StackObject.ability ⟨captured, [], 0⟩).interveningIfHolds s

theorem AbilityInstance.captured_condition (a captured : AbilityInstance α) (source : Object α)
    (board : Board α) (s : State α) (found : a.captureTrigger? source board s = some captured) :
    (StackObject.ability ⟨captured, [], 0⟩).interveningIfHolds s = true := by
  simp only [captureTrigger?, Option.filter_eq_some_iff] at found
  exact found.2

/-- CR 603.2d. Evaluate an increase on the original occurrence seen by the
triggered permanent or card. A death and the corresponding battlefield exit
describe the same cause. -/
def TriggerIncrease.applies (rule : TriggerIncrease) (grantor source : Object α)
    (controller : Player) (board sources : Board α) (s : State α) (event : GameEvent) : Bool :=
  rule.abilitiesOf.matches board source && rule.controllers.includes grantor.controllerOrOwner controller &&
    rule.cause.all fun cause =>
      let occurs := fun e => !(cause.occurrences board grantor e sources (some s.step) s.stackAbilities).isEmpty
      occurs event || match event with
        | .leftBattlefield r (.graveyard _) _ => occurs (.died r)
        | .died r => (board.lookup r).any fun o => occurs (.leftBattlefield r (.graveyard o.card.owner) o.card.counters)
        | _ => false

private def triggerIncreases [DecidableEq α] (book : Rulebook α) (board : Board α) :
    List (Object α × TriggerIncrease) :=
  board.flatMap fun o => o.values.face.abilities.flatMap fun entry =>
    match o.activeText? book entry with
    | some (.staticRules rules) => rules.additionalTriggers.map (o, ·)
    | _ => []

/-- Each original occurrence receives one identity plus the sum of the
applicable increases. Additional occurrences never reapply those increases. -/
def AbilityInstance.triggerInstances (a : AbilityInstance α) (increases : List Nat) : List (AbilityInstance α) :=
  (List.range (increases.sum + 1)).map fun offset => {a with id := a.id + offset}

theorem AbilityInstance.triggerInstances_additive (a : AbilityInstance α) (left right : List Nat) :
    (a.triggerInstances (left ++ right)).length = (a.triggerInstances left).length + right.sum ∧
    ((a.triggerInstances left).map AbilityInstance.id) = (List.range (left.sum + 1)).map (a.id + ·) := by
  simp [triggerInstances, List.sum_append_nat, List.map_map, Function.comp_def, Nat.add_right_comm]

/-- CR 603.1. The condition describes what to observe. The program is the
effect that will resolve later, including modes still to be announced. -/
structure TriggerDeclaration where
  condition : Trigger
  program : AbilityProgram
  interveningIf : Option (RuleCondition [])
  deriving DecidableEq, Repr

def AbilityText.triggerDeclaration? : AbilityText → Option TriggerDeclaration
  | .scoped _ text => text.triggerDeclaration?
  | .triggered condition body test => some ⟨condition, .fixed body, test⟩
  | .modalTriggered condition modes test => some ⟨condition, .awaitingModes modes, test⟩
  | _ => none

theorem AbilityText.has_trigger_declaration_iff (text : AbilityText) :
    text.triggerDeclaration?.isSome = true ↔ text.category = .triggered := by
  induction text <;> simp_all [triggerDeclaration?, category]

/-- CR 107.3m. Only the entry of the ability's own source inherits the
value paid for that permanent spell. Other entry events have their own source. -/
def GameEvent.entryX (event : GameEvent) (source : Object α) : Nat :=
  match event with
  | .enteredBattlefield r => if r == source.ref then source.card.announcedX else 0
  | _ => 0

/-- Collect every matching occurrence from the same board before any player
orders or targets the triggers. Allocate a distinct ID for each occurrence. -/
private def collectEvent [DecidableEq α] (book : Rulebook α) (board : Board α) (s : State α) (event : GameEvent) (sources : Board α) : List (AbilityInstance α) × Nat := Id.run do
  let auras := s.enchantingAtDeparture board event
  let increases : Thunk (List (Object α × TriggerIncrease)) := ⟨fun _ => triggerIncreases book board⟩
  let mut fresh := s.nextAbilityId
  let mut captured := []
  for source in board do
    for (entry, index) in source.values.face.abilities.zipIdx do
      let some ⟨condition, program, interveningIf⟩ :=
        (source.activeText? book entry).bind AbilityText.triggerDeclaration? | continue
      for occurrence in condition.occurrences board source event sources (some s.step) s.stackAbilities do
        let controller := match occurrence with
          | .chaosEnsued _ planarController => planarController
          | _ => source.controllerOrOwner
        let a : AbilityInstance α :=
          ⟨fresh, source.ref, index, entry.key?, controller, .trigger condition occurrence interveningIf, program, [], none, auras, none, [], [], entry.link?, occurrence.entryX source⟩
        let some a := a.captureTrigger? source (sources ++ board) s | continue
        let cause := match event with | .sacrificed .. => event | _ => occurrence
        let extras := increases.get.filterMap fun (grantor, rule) =>
          if rule.applies grantor source controller board sources s cause then some rule.additional else none
        let instances := a.triggerInstances extras
        captured := instances.reverseAux captured
        fresh := fresh + instances.length
  return (captured.reverse, fresh)

/-- CR 603.7d–e. Capture the controller of the resolving stack item. Its
source can already have left the zone where it produced that item. -/
def State.registerDelayed (s : State α) (origin : StackObject α) (condition : Trigger)
    (lifetime : DelayedLifetime) (body : AbilityBody) (test : Option (RuleCondition []) := none) : State α :=
  match origin.currentOrLastSource? s with
  | none => s
  | some source => {s with delayedAbilities := s.delayedAbilities ++
      [⟨origin.id, source, origin.controller, condition, lifetime.bindTurn s.turn, body, test, origin.abilityLink?, origin.costX⟩]}

theorem State.registerDelayed_source_controller (s : State α) (origin : StackObject α)
    (condition : Trigger) (lifetime : DelayedLifetime) (body : AbilityBody) (test : Option (RuleCondition []))
    (found : origin.currentOrLastSource? s = some source) :
    (s.registerDelayed origin condition lifetime body test).delayedAbilities =
      s.delayedAbilities ++ [⟨origin.id, source, origin.controller, condition, lifetime.bindTurn s.turn, body, test, origin.abilityLink?, origin.costX⟩] :=
  by simp [registerDelayed, found]

/-- CR 603.7b. Each pair is one waiting ability and the alternatives for its
causing event. A stated turn duration gives every match its own ability. -/
def DelayedLifetime.groupOccurrences (duration : DelayedLifetime) (matches_ : List β) : List (β × List β) :=
  match duration, matches_ with
  | .once, [] => []
  | .once, first :: rest => [(first, rest)]
  | .thisTurn, xs | .until _, xs => xs.map (·, [])

theorem DelayedLifetime.groupOccurrences_preserve (duration : DelayedLifetime) (xs : List β) :
    ((duration.groupOccurrences xs).flatMap fun (first, rest) => first :: rest) = xs := by
  cases duration with
  | once => cases xs <;> simp [groupOccurrences]
  | thisTurn => induction xs <;> simp_all [groupOccurrences]
  | «until» _ => induction xs <;> simp_all [groupOccurrences]

/-- All simultaneous facts are observed on one board. A one-shot registration
creates one waiting ability with the matching alternatives. A stated duration
creates a separate waiting ability for every occurrence. -/
private def collectDelayed (s : State α) (board sources : Board α) (events : List GameEvent)
    (first : Nat) : List (AbilityInstance α) × List (DelayedAbility α) × Nat := Id.run do
  let mut captured := []
  let mut retained := []
  let mut fresh := first
  for d in s.delayedAbilities do
    let observer := (board.lookup d.source.ref).getD d.source
    let candidates := events.flatMap fun event =>
      (d.condition.occurrences board observer event sources (some s.step) s.stackAbilities d.controller).filterMap fun e =>
        let a : AbilityInstance α := {
          id := fresh, source := observer.ref, index := 0, key := none,
          controller := d.controller, origin := .trigger d.condition e d.interveningIf, program := .fixed d.body,
          lastKnown := [observer], delayed := some ⟨d.creator, []⟩, link := d.link, inheritedX := d.inheritedX}
        (a.captureTrigger? observer (sources ++ board) s).map (e, ·)
    if d.lifetime != .once || candidates.isEmpty then retained := d :: retained
    for ((_, a), alternatives) in d.lifetime.groupOccurrences candidates do
      let saved := alternatives.foldl (fun acc pair => pair.2.lastKnown.foldl AbilityInstance.rememberObject acc) a
      captured := {saved with id := fresh, delayed := some ⟨d.creator, alternatives.map Prod.fst⟩} :: captured
      fresh := fresh + 1
  return (captured.reverse, retained.reverse, fresh)

private def collectOrdinaryBatch [DecidableEq α] (book : Rulebook α) (board : Board α) (s : State α)
    (sources : Board α) : List GameEvent → List (AbilityInstance α) × Nat
  | [] => ([], s.nextAbilityId)
  | [event] => collectEvent book board s event sources
  | event :: rest =>
    let (head, fresh) := collectEvent book board s event sources
    let (tail, last) := collectOrdinaryBatch book board {s with nextAbilityId := fresh} sources rest
    (head ++ tail, last)

def recordEventBatchOn [DecidableEq α] (book : Rulebook α) (board : Board α) (s : State α)
    (events : List GameEvent) (sources : Board α := []) : State α :=
  let (captured, retained, fresh) := match events with
    | [] => ([], s.delayedAbilities, s.nextAbilityId)
    | _ :: _ =>
      let (regular, nextId) := collectOrdinaryBatch book board s sources events
      if s.delayedAbilities.isEmpty then (regular, [], nextId) else
        let (delayed, remaining, last) := collectDelayed s board sources events nextId
        (regular ++ delayed, remaining, last)
  let watched := captured.foldl (fun acc a => acc.watchAbility board a) s
  {s with waiting := s.waiting ++ captured, durationWatches := watched.durationWatches,
          delayedAbilities := retained, nextAbilityId := fresh}

@[simp] theorem recordEventBatchOn_nil [DecidableEq α] (book : Rulebook α) (board : Board α)
    (s : State α) (sources : Board α) : recordEventBatchOn book board s [] sources = s := by
  simp [recordEventBatchOn]

def recordEventOn [DecidableEq α] (book : Rulebook α) (board : Board α) (s : State α) (event : GameEvent) (sources : Board α := []) : State α :=
  recordEventBatchOn book board s [event] sources

def recordEvent [DecidableEq α] (book : Rulebook α) (s : State α) (event : GameEvent) : State α :=
  recordEventOn book s.board s event

/-- Observe blocking on the same completed battlefield as the entry triggers. -/
def recordBlockingEntry [DecidableEq α] (book : Rulebook α) (before entered : State α)
    (pairs : List Block) : State α :=
  let board := entered.board
  recordEventBatchOn book board entered
    ((before.blockingEntryEvents before.pastBlockDeclarationPoint pairs).map GameEvent.blocking)

/-- Apply only the counter changes and retain their receipts for dispatch
after the rest of a simultaneous event has been committed. -/
def applyCounterRequests [DecidableEq α] (book : Rulebook α) (s : State α) (requests : List CounterRequest)
    (viewFor : CounterHolder → Board α) (prior : Option (Board α) := none) : State α × List CounterReceipt :=
  let stamp := s.nextEffectTimestamp
  let (next, receipts) := requests.foldl (init := (s, ([] : List CounterReceipt))) fun (st,rs) req =>
    let (after,e) := req.apply book (viewFor req.holder) st stamp prior
    (after,e.elim rs (· :: rs))
  (next, receipts.reverse)

def recordCounterReceipts [DecidableEq α] (book : Rulebook α) (s : State α) (receipts : List CounterReceipt)
    (before : Board α := []) : State α :=
  if receipts.isEmpty then s else recordEventBatchOn book s.board s (receipts.map GameEvent.countersChanged) before

/-- Entry can provide a prospective board per recipient. All counter triggers
observe the completed event. -/
def changeCounterBatchReporting [DecidableEq α] (book : Rulebook α) (board : Board α) (s : State α)
    (requests : List CounterRequest) (prior : Option (Board α) := none)
    (viewFor : CounterHolder → Board α := fun _ => board) : State α × List CounterReceipt :=
  if requests.isEmpty then (s, []) else
    let (next, receipts) := applyCounterRequests book s requests viewFor prior
    (recordCounterReceipts book next receipts, receipts)

def changeCounterBatch [DecidableEq α] (book : Rulebook α) (board : Board α) (s : State α)
    (requests : List CounterRequest) (prior : Option (Board α) := none)
    (viewFor : CounterHolder → Board α := fun _ => board) : State α :=
  (changeCounterBatchReporting book board s requests prior viewFor).1

/-- CR 122.2/8. The leaving event retains counters from the old generation.
A death trigger additionally requires arrival in the graveyard. -/
private def departureEvents (before : Board α) (s : State α) (sacrificedBy : Option Player) (r : Ref) : List GameEvent := Id.run do
  let some old := before.lookup r | return []
  let some now := s.cards[r.slot]? | return []
  if now.generation != r.next.generation then return []
  let dest := now.place.zone now.owner
  let detached := before.filterMap fun gear => do
    let link ← gear.card.attachment
    guard (gear.ref == r || (link.target == .object r &&
      (s.cards[gear.ref.slot]?).any (·.generation == gear.ref.generation)))
    return GameEvent.attachmentChanged .unattached gear.ref link.target
  if old.zone != .battlefield then return detached
  if let some p := sacrificedBy then return detached ++ [.sacrificed p r dest old.card.counters]
  return detached ++ [.leftBattlefield r dest old.card.counters] ++
    (if old.zone.diesTo dest then [.died r] else [])

private def captureDepartures [DecidableEq α] (book : Rulebook α) (before : Board α) (s : State α) (refs : List Ref)
    (sacrificedBy : Option Player := none) : State α :=
  let leaving := refs.eraseDups
  let cards := leaving.filterMap fun r => do
    let old ← before.lookup r
    guard (old.zone == .graveyard old.card.owner && old.card.kind == .card)
    let now ← s.cards[r.slot]?
    guard (now.generation == r.next.generation && !now.ceased)
    return GraveyardDeparture.mk r old.card.owner (now.place.zone now.owner)
  let events := leaving.flatMap (departureEvents before s sacrificedBy) ++
    (if cards.isEmpty then [] else [.cardsLeftGraveyards cards])
  if events.isEmpty then s else
    let deaths := creatureDeathsIn before events
    let after := if deaths == 0 then s else {s with creatureDeathsThisTurn := s.creatureDeathsThisTurn + deaths}
    recordEventBatchOn book before after events

/-- Casting and entry often move a card from hand or stack without ending
any attachment. Inspect the physical sources first and derive the pre-move
characteristics only when the transition can produce a departure event. -/
private def captureCardDepartures [DecidableEq α] (book : Rulebook α) (before after : State α)
    (refs : List Ref) : State α :=
  let observed := refs.any fun r => before.cards[r.slot]?.any fun c =>
    let z := c.place.zone c.owner
    z == .battlefield || z == .graveyard c.owner || c.attachment.isSome
  if observed || before.cards.any (fun c => c.attachedTo.any refs.contains) then
    captureDepartures book before.board after refs
  else after

/-- All replacements see the position before this group entered. All entry
triggers see the resulting board after every entrant has its status and counters. -/
def finishEntry [DecidableEq α] (book : Rulebook α) (before after : State α) (refs : List Ref)
    (additional : List CounterRequest := []) (otherDepartures : List Ref := []) : State α :=
  let prospective := after.board
  let base := before.baseBoard
  let viewFor := fun r : Ref => if refs.length ≤ 1 then prospective else Id.run do
    let some c := after.cards[r.slot]? | return base
    let others := if r.slot ≥ before.cards.length then base else base.filter (·.ref.slot != r.slot)
    return after.deriveBoard (others ++ [c.baseObject r.slot])
  let entrants := refs.filterMap fun r => (viewFor r).lookup r
  let entered := entrants.foldl (fun st o => Id.run do
    let some controller := o.values.controller | return st
    let f := o.values.face
    let tapped := f.abilities.any fun a => match o.activeText? book a .battlefield with
      | some (.staticRules rules) => rules.entersTappedIf.any (·.holds before.board controller)
      | _ => false
    let opponent := if f.abilities.contains .chooseOpponentAsEnters then some controller.opponent else o.card.chosenPlayer
    return st.edit o.ref fun c =>
      {c with tapped := c.tapped || tapped, chosenPlayer := opponent, protector := f.duelProtector? controller}) after
  let requests := entrants.flatMap (·.entryCounters book)
  -- The same player putting counters of the same kind on one entrant is a
  -- single placement, including counters supplied by the resolving instruction.
  let groups := groupsBy (requests ++ additional) fun req => (req.holder, req.kind, req.actor, req.byEffect)
  let placements := groups.filterMap fun group => do
    let first ← group.head?
    return {first with delta := (group.map CounterRequest.delta).sum}
  let entered := changeCounterBatch book prospective entered placements (some before.board) fun
    | .object r => viewFor r
    | .player _ => prospective
  let entered := before.observeTransition entered
  let previous := refs.filterMap fun r =>
    if r.generation == 0 then none else some (Ref.mk r.slot (r.generation - 1))
  let entered := captureCardDepartures book before entered (previous ++ otherDepartures)
  let board := entered.board
  let facts := refs.flatMap fun r =>
    let link := (board.lookup r).bind (·.card.attachment)
    .enteredBattlefield r :: (link.map fun l => GameEvent.attachmentChanged .attached r l.target).toList
  recordEventBatchOn book board entered facts

def Object.entryFormOptions (o : Object α) : List (List EntryForm) :=
  o.values.face.abilities.filterMap fun
    | .chooseEntryForm a b more => some (a :: b :: more)
    | _ => none

def prospectiveEntry? [DecidableEq α] (book : Rulebook α) (s : State α) (r : Ref)
    (controller : Player) (attachment := EntryAttachment.choose) : Option (State α) := do
  let c ← s.cards[r.slot]?
  guard (!c.ceased && !c.isToken && c.generation == r.generation && c.place.zone c.owner != .battlefield)
  let entered := s.moveToTop r (.battlefield controller)
  let ref := {r with generation := r.generation + 1}
  guard ((entered.cards[r.slot]?).any (fun card => card.generation == ref.generation &&
        card.place == .battlefield controller))
  let entering := if c.place.zone c.owner == .stack then
    let next := if c.kind == .spellCopy || c.kind == .cardCopy then
      entered.edit ref fun card => {card with kind := .token}
      else entered
    {next with
      effects := next.effects.map (Effect.followPermanentSpell r ref)
      damageRules := next.damageRules.map fun rule =>
          if rule.chosen == some (.object r) then {rule with permanent := some ref} else rule}
    else entered
  let before := s.board
  let board := entering.board
  let entrant ← board.lookup ref
  guard (attachment != .choose || entrant.values.face.isAura || !entrant.entryFormOptions.isEmpty || !entryForbidden book before board (before.lookup r) entrant)
  return entering

def Object.entryNameRules [DecidableEq α] (o : Object α) (book : Rulebook α) : List (Option AbilityLink × FaceCriterion) :=
  o.values.face.abilities.filterMap fun a => do
    let .staticRules rules ← o.activeText? book a .battlefield | none
    let test ← rules.chooseNameAsEnters
    guard (!(book.cardNameChoices test).isEmpty)
    return (a.link?, test)

def Object.entryNames [DecidableEq α] (o : Object α) (book : Rulebook α) : List FaceCriterion :=
  (o.entryNameRules book).map Prod.snd

private def prepareEntryForms (next : State α) (o : Object α) (choices : List Nat) :
    Option (State α × List (List EntryForm)) := do
  let requests := o.entryFormOptions
  guard (choices.length ≤ requests.length)
  if choices.isEmpty then return (next,requests)
  let forms ← (requests.zip choices).mapM (fun (options,i) => options[i]?)
  let start := next.nextEffectTimestamp
  let marked := next.edit o.ref fun c => {c with entryForms := forms.zipIdx.map fun (f,i) => (start+i,f)}
  return (marked,requests.drop choices.length)

private def refusedEntry (s : State α) (r : Ref) : State α :=
  if (s.cards[r.slot]?).any (fun c => c.place.zone c.owner == .stack) then s.moveToTop r .graveyard else s

private def preparedEntry [DecidableEq α] (book : Rulebook α) (s next : State α) (r : Ref)
    (tapped : Bool) (names : List String) (link : Option Attachment := none) (recheck := false) : Option (State α) :=
  let entrant := {r with generation := r.generation + 1}
  let marked := if !tapped && names.isEmpty then next else
    let rules := ((next.board.lookup entrant).map (·.entryNameRules book)).getD []
    next.edit entrant fun c => (rules.zip names).foldl (fun acc (rule,name) => acc.rememberName rule.1 name)
      {c with tapped := c.tapped || tapped}
  let linked := match link with
    | none => marked
    | some a => marked.edit entrant fun c => {c with attachment := some a,attachmentTimestamp := next.nextEffectTimestamp}
  if recheck || !names.isEmpty || link.isSome || (linked.cards[r.slot]?).any (fun c => !c.entryForms.isEmpty) then
    let board := linked.board
    if (board.lookup entrant).any (entryForbidden book s.board board (s.board.lookup r)) then none else some linked
  else some linked

/-- CR 610.3. Prepare each return against the same pre-event state. The outer
Option rejects a missing or invalid player choice. A legal but impossible
entry, such as an Aura without any host, has no arriving card. -/
private def prepareReturnEntry? [DecidableEq α] (book : Rulebook α) (s : State α)
    (r : Ref) (p : Player) (answer : Option ReturnEntryChoice) : Option (Option (Card α)) := do
  let some next := prospectiveEntry? book s r p | do
    guard answer.isNone
    return none
  let entrant ← next.board.lookup r.next
  let forms := (answer.map (·.forms)).getD []
  let names := (answer.map (·.names)).getD []
  let host := answer.bind (·.attachTo)
  guard (answer.all fun a => a.player == p && (!forms.isEmpty || !names.isEmpty || host.isSome))
  let (marked,[]) ← prepareEntryForms next entrant forms | none
  let o ← marked.board.lookup r.next
  let nameRules := o.entryNames book
  guard (nameRules.length == names.length)
  let chosen ← (nameRules.zip names).mapM fun (test,name) => book.resolveName? test name
  let plan := o.entryAttachment s.board .choose
  if plan == .impossible then
    guard host.isNone
    return none
  let link ← match plan with
    | .impossible => none
    | .ready link => do guard host.isNone; pure link
    | .select options => do
      let target ← host
      guard (options.contains target)
      pure (some (o.attachmentFor target))
  let some ready := preparedEntry book s marked r false chosen link true | return none
  return ready.cards[r.slot]?

/-- CR 610.3d. Move every eligible card first, then observe a single entry
batch. No return is placed on the stack. -/
def applyZoneReturns [DecidableEq α] (book : Rulebook α) (before : State α)
    (returns : List ZoneReturn) : State α := Id.run do
  let mut after := before
  let mut entries := []
  let mut other := []
  for claim in returns do
    let r := claim.object
    let some o := before.board.lookup r | continue
    if o.card.isToken then continue
    match claim.returnTo with
    | .battlefield p =>
      let inputs := after.returnInputs.getD []
      let answer := inputs.find? (·.object == r)
      let some prepared := prepareReturnEntry? book before r p answer | return {before with returnInputs := none}
      if let some choice := answer then after := {after with returnInputs := some (inputs.erase choice)}
      let some c := prepared | continue
      after := after.moveToTop r (.battlefield p) (before := some before.board)
      after := after.edit r.next fun actual => {actual with
        entryForms := c.entryForms, chosenCardNames := c.chosenCardNames, linkedCardNames := c.linkedCardNames,
        attachment := c.attachment, attachmentTimestamp := c.attachmentTimestamp}
      entries := r.next :: entries
    | dest =>
      after := after.moveToTop r dest (before := some before.board)
      other := r :: other
  return if entries.isEmpty then captureCardDepartures book before after other.reverse
    else finishEntry book before after entries.reverse (otherDepartures := other.reverse)

/-- Departing permanents are identified by generation. Ordinary departure
triggers observe the event before the second one-shot effects take place. -/
def recordDepartures [DecidableEq α] (book : Rulebook α) (before : Board α) (s : State α)
    (refs : List Ref) (sacrificedBy : Option Player := none) : State α :=
  let next := captureDepartures book before s refs sacrificedBy
  if s.zoneReturns.isEmpty then next else
    let departed := fun r => refs.contains r && (before.lookup r).any (·.zone == .battlefield) &&
      (s.cards[r.slot]?).any (·.generation == r.next.generation)
    let (due,later) := s.zoneReturns.partition (fun claim => departed claim.untilLeaves)
    let next := {next with zoneReturns := later.filter (fun claim => (next.board.lookup claim.object).isSome)}
    if due.isEmpty then next else applyZoneReturns book next due

def recordCardDepartures [DecidableEq α] (book : Rulebook α) (before after : State α) (refs : List Ref) :=
  if before.zoneReturns.isEmpty then captureCardDepartures book before after refs else
    recordDepartures book before.board after refs

def recordDeparture [DecidableEq α] (book : Rulebook α) (before : Board α) (s : State α) (r : Ref) :=
  recordDepartures book before s [r]

/-- Commit the whole selection against one pre-move board before looking
for triggers. Each card's destination uses its own owner. -/
private def moveTogether [DecidableEq α] (book : Rulebook α) (s : State α) (objects : List Ref)
    (destination : Place) : State α :=
  let before := s.board
  let refs := objects.eraseDups
  let moved := refs.foldl (fun st r => st.moveToTop r destination (before := some before)) s
  recordDepartures book before moved refs

def exileTogether [DecidableEq α] (book : Rulebook α) (s : State α) (objects : List Ref) : State α :=
  moveTogether book s objects .exile

def returnToHandTogether [DecidableEq α] (book : Rulebook α) (s : State α) (objects : List Ref) : State α :=
  moveTogether book s objects .hand

/-- The effect that puts a card onto the battlefield can also give it entry counters. -/
private def finishCardEntry [DecidableEq α] (book : Rulebook α) (before next : State α)
    (r : Ref) (afterEntry : EntryNameReturn) : State α :=
  let next := match afterEntry with
    | .enterWithCounters _ _ (some key) => next.rememberArrival (some key) (some r) .battlefield
    | _ => next
  let extra := match afterEntry with
    | .enterWithCounters counters _ _ => (next.board.lookup r).toList.flatMap fun o =>
        counters.eraseDups.map fun kind =>
          ⟨.object r, kind, counters.count kind, o.values.controller, true⟩
    | _ => []
  finishEntry book before next [r] extra

/-- Both a fully witnessed move and a suspended resolution use this same
entry computation. Until all forms are chosen the entrant stays in its old zone. -/
private def prepareChosenEntry? [DecidableEq α] (book : Rulebook α) (s : State α) (r : Ref)
    (controller : Player) (tapped : Bool) (names : List String) (forms : List Nat) (intent : EntryAttachment)
    (afterEntry : EntryNameReturn) : Option (State α × Option (Player × ResolutionQuestion α)) := do
  let next ← prospectiveEntry? book s r controller intent
  let ref := {r with generation := r.generation + 1}
  let initial ← next.board.lookup ref
  let (marked,remaining) ← prepareEntryForms next initial forms
  let o ← if forms.isEmpty then some initial else marked.board.lookup ref
  if let options :: _ := remaining then
    return (s,some (o.controllerOrOwner,.entryForm options (.entering r controller tapped names forms afterEntry)))
  let criteria := o.entryNames book
  guard (criteria.length == names.length)
  let chosen ← (criteria.zip names).mapM fun (test,name) => book.resolveName? test name
  match o.entryAttachment s.board intent with
  | .ready link =>
    let some ready := preparedEntry book s marked r tapped chosen link (intent != .choose || o.values.face.isAura)
      | return (refusedEntry s r,none)
    let finish := fun st => finishCardEntry book s st ref afterEntry
    if let .enterBlocking request := afterEntry then
      match ready.entryBlockOptions ready.board ref request with
      | [] => return (finish ready, none)
      | [attacker] =>
        let pairs : List Block := [⟨ref,attacker⟩]
        let entered := finish {ready with toCombatState := ready.addBlockingEntrants pairs}
        return (recordBlockingEntry book s entered pairs, none)
      | options =>
        let use := CombatEntryUse.card r controller tapped names forms (link.map (·.target))
        return (s, some (ready.active.opponent, .entryAttacker ref options use))
    let .enterAttacking request := afterEntry | return (finish ready,none)
    match s.entryAttackOptions ready.board ref request with
    | [] => return (finish ready,none)
    | [t] => return (finish {ready with toCombatState := ready.addAttackingEntrant ref t},none)
    | options =>
      let use := CombatEntryUse.card r controller tapped names forms (link.map (·.target))
      return (s, some (ready.active, .entryDefender options ref (.entry use)))
  | .select options => return (s,some (o.controllerOrOwner,.attachmentChoice options (.card r controller tapped names forms afterEntry)))
  | .impossible => return (refusedEntry s r,none)

/-- Supply witnesses for as-entry names, forms and attachments without a resolution prompt. -/
def enterBattlefield? [DecidableEq α] (book : Rulebook α) (s : State α) (r : Ref)
    (controller : Player) (tapped := false) (names : List String := []) (forms : List Nat := [])
    (attachment := EntryAttachment.choose) : Option (State α) := do
  let (entered,none) ← prepareChosenEntry? book s r controller tapped names forms attachment .resumeInstructions | none
  return entered

def EntryNameReturn.attachment (afterEntry : EntryNameReturn) (origin : StackObject α) : EntryAttachment :=
  match afterEntry,origin with
  | .finishSpell,.spell o => if o.values.face.isAura then .specified (origin.targets.head?.bind Target.attachmentTarget?) else .choose
  | .enterWithCounters _ attachment _,_ => attachment
  | .resumeWithAttachment host,_ => .specified host
  | _,_ => .choose

def enterAfterNames? [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (r : Ref) (p : Player) (tapped : Bool) (afterEntry : EntryNameReturn)
    (names : List String) (forms : List Nat) (choice : Option AttachmentTarget := none) : Option (State α) := do
  let intent := (choice.map (fun h => EntryAttachment.specified (some h))).getD (afterEntry.attachment origin)
  let (entered,remaining) ← prepareChosenEntry? book s r p tapped names forms intent afterEntry
  let some (chooser,question) := remaining | return entered
  return {s with resolutionPrompt := some ⟨chooser,question,origin,[]⟩}

def enterDuringResolution? [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (r : Ref) (p : Player) (tapped : Bool) (afterEntry : EntryNameReturn) : Option (State α) := do
  let next ← prospectiveEntry? book s r p (afterEntry.attachment origin)
  let o ← next.board.lookup {r with generation := r.generation + 1}
  match o.entryNames book with
  | [] =>
    if o.entryFormOptions.isEmpty && !o.values.face.isAura && afterEntry.attachment origin == .choose &&
        (match afterEntry with | .enterAttacking _ | .enterBlocking _ => false | _ => true) then
      return finishCardEntry book s (← preparedEntry book s next r tapped []) r.next afterEntry
    else enterAfterNames? book s origin r p tapped afterEntry [] []
  | test :: rest =>
    let question := ResolutionQuestion.cardName test (book.cardNameChoices test) (.enter r p tapped [] rest afterEntry)
    return {s with resolutionPrompt := some ⟨o.controllerOrOwner,question,origin,[]⟩}

def enterBattlefield [DecidableEq α] (book : Rulebook α) (s : State α) (r : Ref)
    (controller : Player) : State α := (enterBattlefield? book s r controller).getD s

end Qedh
