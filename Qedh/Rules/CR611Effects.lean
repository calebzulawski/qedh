import Qedh.Rules.CR725Ending
import Qedh.Rules.CR605TriggeredMana
import Qedh.Rules.CR608Divisions
import Qedh.Rules.CR712DoubleFaced
import Qedh.Rules.CR118Costs
import Qedh.Rules.CR114Emblems
import Qedh.Rules.CR107Numbers
import Qedh.Rules.CR106Mana
import Qedh.Rules.CR104Ending
import Qedh.Rules.CR610OneShotEffects
import Qedh.Rules.CR607Linked
import Qedh.Rules.CR102Players
import Qedh.Rules.CR707Copies
import Qedh.Rules.CR120Damage
import Qedh.Rules.CR609DamageSources
import Qedh.Rules.CR121Draw
import Qedh.Rules.CR123Stickers
import Qedh.Rules.CR701Scry
import Qedh.Rules.CR701Search
import Qedh.Rules.CR701Shuffle
import Qedh.Rules.CR701Attach
import Qedh.Rules.CR701Exchange
import Qedh.Rules.CR701Double
import Qedh.Rules.CR701Actions
import Qedh.Rules.CR701Play
import Qedh.Rules.CR509AssignedBlocks
import Qedh.Rules.CR508Reselection

namespace Qedh

/-- CR 611.2 and 613.4c. A resolving instruction fixes the affected object by
generation. Cleanup removes this component under CR 514.2. -/
def modifyUntilEndOfTurn (r : Ref) (delta : Stats) (timestamp : Nat) : Effect α where
  layer := .ptModify
  timestamp
  selector := .ref r
  change := .addStats delta
  duration := .untilEndOfTurn

def PlayerSelection.players (which : PlayerSelection slots) (s : State α) (origin : StackObject α) (targets : TargetBindings slots) : List Player :=
  let order := duelSeating.apnap s.active
  match which with
  | .one who => (who.resolve s origin targets).toList
  | .controller => [origin.controller]
  | .opponentsOf who => ((who.resolve s origin targets).map duelSeating.opponents).getD []
  | .eachPlayer => order
  | .target i => (i.read targets).toList
  | .group i => order.filter (i.read targets |>.contains ·)

private def entryBlockRequest (which : Option (ObjectOperand slots)) (s : State α)
    (origin : StackObject α) (targets : TargetBindings slots) : EntryBlock :=
  match which with
  | none => .choose
  | some operand => .specified ((operand.live? s origin targets).map Object.ref)

private def AttackDestination.request (defender : AttackDestination slots) (s : State α)
    (origin : StackObject α) (targets : TargetBindings slots) : EntryAttack :=
  match defender with
  | .choose => .choose
  | .player who => .specified ((who.resolve s origin targets).map Target.player)
  | .permanent object => .specified ((object.live? s origin targets).map fun d => .object d.ref)

private def ObjectSelection.refs (which : ObjectSelection slots) (s : State α) (origin : StackObject α)
    (targets : TargetBindings slots) : List Ref :=
  let live := fun (operand : ObjectOperand slots) => ((operand.live? s origin targets).map Object.ref).toList
  match which with
  | .linkedObjects zone channel => s.board.linkedObjects (origin.linkKey? channel) zone
  | .hands whose => (whose.players s origin targets).flatMap fun p => (s.board.handCards p).map Object.ref
  | .cardsIn zone whose condition =>
    let b := s.board
    ((whose.resolve s origin targets).toList.flatMap (fun p => b.inZone (zone.ofPlayer p))).filterMap fun o =>
      if o.card.kind == .card && condition.matches b o then some o.ref else none
  | .attacking => s.attackingCreatures
  | .blockedBy which sole => (live which).flatMap (s.attackersBlockedBy · sole)
  | .dividedObjects group => (group.read targets).filterMap fun | (.object r, _) => some r | _ => none
  | .bound group => (group.read targets).filter (s.board.lookup · |>.isSome)
  | .tappedForCost => match origin with
    | .ability a => a.ability.costTaps.filter (s.board.lookup · |>.isSome)
    | .spell _ => []
  | .one operand => live operand
  | .source => live .source
  | .target i => live (.object i)
  | .controlledBy who f exceptSlot =>
    let b := s.board
    let p := who.resolve s origin targets
    let excluded := exceptSlot.bind (·.read targets)
    (b.filter fun o => p.isSome && o.zone == .battlefield && o.values.controller == p &&
      excluded != some o.ref && f.matches b o).map Object.ref
  | .bearer type => live (.bearer type)
  | .namedBySource scope =>
    let b := s.board
    let names := ((origin.currentOrLastSource? s).map (·.card.namesFor origin.abilityLink?)).getD []
    (b.filter fun o => scope.matches b o && names.any o.values.face.hasName).map Object.ref
  | .enchantingAuras => match origin with
    | .spell _ => []
    | .ability e => (e.ability.enchantingAuras.map EnchantingAura.current).filter (s.board.lookup · |>.isSome)
  | .eventArrivals => match origin with
    | .ability e => match e.ability.origin with
      | .trigger _ event _ => event.liveArrivals s.board
      | _ => []
    | _ => []
  | .relativePermanents controllers f =>
    let b := s.board
    (b.filter fun o => o.zone == .battlefield && o.values.controller.any (controllers.includes origin.controller) &&
      f.matches b o).map Object.ref
  | .permanents f =>
    let b := s.board
    (b.filter ((ObjectDescription.permanent.select f).matches b)).map Object.ref
  | .controlled f =>
    let b := s.board
    (b.filter fun o => o.zone == .battlefield && o.values.controller == some origin.controller && f.matches b o).map Object.ref

/-- A singleton keeps its direct object reference in saved states. -/
def ObjectFilter.fixedRecipients : List Ref → ObjectFilter
  | [r] => .ref r
  | rs => .refs rs

theorem ObjectFilter.matches_fixedRecipients (rs : List Ref) (b : Board α) (o : Object α) :
    (ObjectFilter.fixedRecipients rs).matches b o = rs.contains o.ref := by
  match rs with
  | [] => rfl
  | [r] => simp [fixedRecipients,ObjectFilter.matches,Bool.beq_eq_decide_eq,eq_comm]
  | _ :: _ :: _ => rfl

/-- CR 611.2c, 613.6. Each layer gets one indivisible part of the resolving
effect, carrying the same original identities, duration, source and timestamp. -/
def Effect.fromResolution (origin : StackObject α) (refs : List Ref) (time : Nat) (duration : Duration)
    (parts : List (Layer × Modification α)) : List (Effect α) :=
  if refs.isEmpty then [] else
    (parts.map Prod.fst).eraseDups.filterMap fun l => do
      let first :: rest := parts.filterMap (fun (k,op) => if k == l then some op else none) | none
      return {layer := l, timestamp := time, selector := .fixedRecipients refs, change := first,
              additional := rest, duration, resolvedFrom := some origin}

theorem Effect.fromResolution_shared (origin : StackObject α) (refs : List Ref) (time : Nat) (d : Duration)
    (parts : List (Layer × Modification α)) {e : Effect α}
    (h : e ∈ Effect.fromResolution origin refs time d parts) :
    e.selector = .fixedRecipients refs ∧ e.timestamp = time ∧
      e.duration = d ∧ e.resolvedFrom = some origin := by
  unfold fromResolution at h
  split at h
  · simp at h
  obtain ⟨l,_,he⟩ := List.mem_filterMap.mp h
  dsimp only at he
  split at he
  · cases Option.some.inj he
    exact ⟨rfl,rfl,rfl,rfl⟩
  · contradiction

def ResolvingChange.components (changes : List (ResolvingChange ν)) (value : ν → Int) (p : Player) :
    List (Layer × Modification α) :=
  changes.map fun c => (c.evaluate value).component p

/-- CR 611.2d. Every component stored in a layer contains exactly the operands
evaluated on resolution, in printed order. Subsequent boards play no part in them. -/
theorem Effect.fromResolution_fixes_values (origin : StackObject α) (refs : List Ref) (time : Nat) (d : Duration)
    (changes : List (ResolvingChange ν)) (value : ν → Int) {e : Effect α}
    (created : e ∈ Effect.fromResolution origin refs time d (ResolvingChange.components changes value origin.controller)) :
    e.change :: e.additional = (ResolvingChange.components (α := α) changes value origin.controller).filterMap
      (fun (l,c) => if l == e.layer then some c else none) := by
  unfold fromResolution at created
  split at created
  · simp at created
  obtain ⟨layer,_,he⟩ := List.mem_filterMap.mp created
  dsimp only at he
  split at he
  · cases Option.some.inj he
    simp_all
  · contradiction

private def addContinuousGroups (s : State α) (origin : StackObject α) (duration : Duration)
    (groups : List (List Ref × List (Layer × Modification α))) : State α :=
  let stamp := s.nextEffectTimestamp
  let bound := duration.bindTurn s.turn
  let effects := groups.flatMap fun (refs, parts) => Effect.fromResolution origin refs stamp bound parts
  {s with effects := s.effects ++ effects}

private def applyContinuousGroups (s : State α) (origin : StackObject α) (duration : Duration)
    (groups : List (List Ref × List (Layer × Modification α))) : State α :=
  if !duration.canBegin s origin then s else s.observeTransition (addContinuousGroups s origin duration groups)

/-- Publish exchange events only after both assignments have taken effect. -/
def Exchange.perform [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (env : TargetBindings slots) (what : Exchange slots) : State α := Id.run do
  let some plan := what.plan? book s origin env | return s
  let parts := plan.effects.map (ExchangeEffect.component (α := α))
  let groups := (parts.map Prod.fst).eraseDups.map fun r =>
    ([r], parts.filterMap fun (ref, part) => if ref == r then some part else none)
  let changed := (addContinuousGroups s origin .indefinite groups).withLifeChanges plan.life
  let next := s.observeTransition changed
  return recordEventBatchOn book next.board next (plan.life.filterMap (·.event? origin.sourceRef))

theorem Exchange.perform_of_impossible [DecidableEq α] (book : Rulebook α) (s : State α)
    (origin : StackObject α) (env : TargetBindings slots) (what : Exchange slots)
    (h : what.plan? book s origin env = none) : what.perform book s origin env = s := by
  simp [perform, h]

private def applyContinuous (s : State α) (origin : StackObject α) (refs : List Ref)
    (parts : List (Layer × Modification α)) (duration : Duration) : State α :=
  applyContinuousGroups s origin duration [(refs, parts)]

private def ObjectSelection.placeCounters [DecidableEq α] (objects : ObjectSelection slots)
    (book : Rulebook α) (s : State α) (origin : StackObject α) (targets : TargetBindings slots)
    (chosen : Option StickerId) (kind : CounterKind) (expr : NumberExpr slots) :=
  let amount := (expr.eval s origin targets chosen).toNat
  let requests := (objects.refs s origin targets).eraseDups.map fun r =>
    CounterRequest.mk (.object r) kind amount (some origin.controller) true
  changeCounterBatchReporting book s.board s requests

private def DamageDestination.resolve (s : State α) (origin : StackObject α) (targets : TargetBindings slots) :
    DamageDestination slots → Option Target
  | .target slot => slot.read targets
  | .player who => (who.resolve s origin targets).map Target.player
  | .source => some (.object origin.sourceRef)

private def DamageAssignment.event? (spec : DamageAssignment slots) (s : State α) (origin : StackObject α)
    (targets : TargetBindings slots) (chosen : Option StickerId) : Option (DamageEvent α) := do
  let info := spec.dealer.information? s origin targets
  let source ← match spec.dealer with
    | .source => some origin.sourceRef
    | _ => info.map Object.ref
  return ⟨source,info,← spec.recipient.resolve s origin targets,(spec.amount.eval s origin targets chosen).toNat,false⟩

private def damageRecipient [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (t : Target) (amount : Nat) : State α :=
  dealDamage book s [⟨origin.sourceRef,origin.currentOrLastSource? s,t,amount,false⟩]

/-- CR 400.7j. Use the same zone transition and departure triggers for each move.
A blocked move or a hidden destination produces an empty local binding. -/
def ObjectOperation.run [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (targets : TargetBindings slots) : ObjectOperation slots → State α × Option Ref
  | .gainControl operand duration => Id.run do
    let some o := operand.live? s origin targets | return (s,none)
    if o.zone != .battlefield then return (s,none)
    let next := applyContinuous s origin [o.ref] [(.control,.setController origin.controller)] duration
    let gained := o.values.controller != some origin.controller &&
      (next.board.lookup o.ref).any (·.values.controller == some origin.controller)
    return (next, if gained then some o.ref else none)
  | .move operand destination =>
    match operand.live? s origin targets with
    | none => (s,none)
    | some o =>
      let moved := s.moveToTop o.ref destination.place
      let after := recordDeparture book s.board moved o.ref
      (after, after.publicSuccessor? o.ref)

  | .moveUntilLeaves operand destination boundary under => Id.run do
    let some o := operand.live? s origin targets | return (s,none)
    let some permanent := boundary.reference? s origin targets | return (s,none)
    let controller := under.bind (SinglePlayer.resolve s origin targets)
    if under.isSome && controller.isNone then return (s,none)
    return moveUntilDeparture book s o.ref destination permanent.ref controller

private def State.grantPhases (s : State α) (recipient : Option Player) (phases : List ScheduledPhase) : State α :=
  match recipient with
  | none => s
  | some p =>
    let granted := s.currentTurnPhases.insert s.step.phase s.active p phases
    if granted.plan == s.turnPhases.plan then s else {s with turnPhases := granted}

/-- An instruction result exists exactly when the named live object acquired a new,
public incarnation. A replacement may change the destination of the attempted move. -/
theorem ObjectOperation.move_result_iff [DecidableEq α] (book : Rulebook α) (s : State α)
    (origin : StackObject α) (env : TargetBindings slots) (operand : ObjectOperand slots)
    (destination : MoveDestination) (r : Ref) :
    let (after, result) := (ObjectOperation.move operand destination).run book s origin env
    result = some r ↔
      ∃ old, operand.live? s origin env = some old ∧ old.ref.next = r ∧
        ∃ newObject, after.board.lookup r = some newObject ∧
          newObject.zone.isPublic = true := by
  cases h : operand.live? s origin env with
  | none => simp [run,h]
  | some old =>
    simp only [run,h,Option.some.injEq,exists_eq_left']
    rw [State.publicSuccessor_iff]
    constructor <;> rintro ⟨rfl,rest⟩ <;> exact ⟨rfl,rest⟩

def Instruction.apply [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α) (targets : TargetBindings slots) (op : Instruction slots) (chosen : Option StickerId := none) : State α :=
  match op with
  | .nothing => s
  | .noteValue value channel => s.noteForLink (origin.linkKey? channel) value
  | .noteNumber value channel => s.noteForLink (origin.linkKey? channel) (.number (value.eval s origin targets chosen))
  | .ifLastNoted value body channel =>
    if (s.valuesForLink (origin.linkKey? channel)).head? == some value then
      body.apply book s origin targets chosen else s
  | .withNotedNumber channel body =>
    match (s.valuesForLink (origin.linkKey? channel)).head? with
    | some (.number n) => body.apply book s origin (targets.bindNumber n) chosen
    | _ => s
  | .rememberArrival result zone channel => s.rememberArrival (origin.linkKey? channel) (result.read targets) zone
  | .delay event lifetime newTargets body test divisionTotals =>
    s.registerDelayed origin event lifetime
      {targetSlots := newTargets, divisionTotals, instructions := [.withCaptured slots targets body]} test
  | .withCaptured _ bindings body => body.apply book s origin (targets.append bindings) chosen
  | .withNumber value body =>
    body.apply book s origin (targets.bindNumber (value.eval s origin targets chosen)) chosen
  | .search spec op => Id.run do
    let some (p,plan) := spec.resolve? s origin targets | return s
    let body : SelectionBody := ⟨slots,op,targets,chosen⟩
    if spec.optional then return {s with resolutionPrompt := some ⟨p,.offerSearch plan body,origin,[]⟩}
    return beginSearch book s p plan origin body
  | .revealCards who objects => Id.run do
    let some p := who.resolve s origin targets | return s
    return Qedh.revealCards book s p (objects.refs s origin targets)
  | .withSelection objects mode body => Id.run do
    let refs := (objects.refs s origin targets).eraseDups
    let run := fun selected => body.apply book s origin (targets.bindObjects selected) chosen
    match mode with
    | .all => return run refs
    | .chooseOne who =>
      let some p := who.resolve s origin targets | return run []
      match refs with
      | [] => return run []
      | _ =>
        let choice : SelectionBody := ⟨slots, body, targets, chosen⟩
        return {s with resolutionPrompt := some ⟨p,.instructionChoice (.bindObject refs choice),origin,[]⟩}
  | .discardCards objects => discardDuringResolution book s origin (objects.refs s origin targets)
  | .discardCard card => ((card.live? s origin targets).map fun o => s.discardCard o.ref book).getD s
  | .withResult operation body =>
    let (moved, result) := operation.run book s origin targets
    body.apply book (s.observeTransition moved) origin (targets.bindObject result) chosen
  | .crewVehicle => Id.run do
    let .ability a := origin | return s
    let r := origin.sourceRef
    let next := if (s.board.lookup r).any (·.zone == .battlefield) then
      applyContinuous s origin [r] [(.typeLine,.typeLine [.addTypes [.artifact,.creature]])] .untilEndOfTurn else s
    let crew := a.ability.costTaps
    return recordEvent book next (.becameCrewed r crew)
  | .attach equipment host asCreature => Id.run do
    let some gear := equipment.live? s origin targets | return s
    let some bearer := host.live? s origin targets | return s
    return s.attachArtifact book gear.ref (.object bearer.ref) asCreature
  | .attachOneOf gear recipients => Id.run do
    let some source := gear.live? s origin targets | return s
    let options := ((recipients.filterMap (fun who => who.resolve s origin targets)).filter (source.canAttach s.board ·)).eraseDups
    match options with
    | [] => return s
    | [host] => return s.attachPermanent book source.ref host
    | _ => return {s with resolutionPrompt := some ⟨source.controllerOrOwner,.attachmentChoice options (.move source.ref),origin,[]⟩}
  | .attachToPlayer gear who => Id.run do
    let some o := gear.live? s origin targets | return s
    let some p := who.resolve s origin targets | return s
    return s.attachPermanent book o.ref (.player p)
  | .putBlocking what who attacker tapped => Id.run do
    let some o := what.live? s origin targets | return s
    let some p := who.resolve s origin targets | return s
    let request := entryBlockRequest attacker s origin targets
    return (enterDuringResolution? book s origin o.ref p tapped (.enterBlocking request)).getD s
  | .createBlockingTokens who spec count attacker =>
    Qedh.createBlockingTokens book s (who.players s origin targets) spec count origin (entryBlockRequest attacker s origin targets)
  | .createAttackingTokens who spec count defender tapped =>
    createTokenFaces book s (who.players s origin targets) spec.face count (some origin)
      (combat := .attacking (defender.request s origin targets)) (tapped := tapped)
  | .putAttacking what who defender tapped => Id.run do
    let some o := what.live? s origin targets | return s
    let some p := who.resolve s origin targets | return s
    let request := defender.request s origin targets
    return (enterDuringResolution? book s origin o.ref p tapped (.enterAttacking request)).getD s
  | .putOnBattlefield what who host tapped counters channel => Id.run do
    let some o := what.live? s origin targets | return s
    let some p := who.resolve s origin targets | return s
    let after := match host with
      | none => EntryNameReturn.resumeInstructions
      | some which => .resumeWithAttachment (which.resolve s origin targets)
    let key := channel.bind origin.linkKey?
    let after := if counters.isEmpty && key.isNone then after else .enterWithCounters counters (after.attachment origin) key
    return (enterDuringResolution? book s origin o.ref p tapped after).getD s
  | .createAttachedTokens who definition count host => Id.run do
    let some face := definition.face? book | return s
    return createTokenFaces book s (who.players s origin targets) face count (some origin) (some (.specified (host.resolve s origin targets)))
  | .unattach equipment => match equipment.live? s origin targets with
    | some gear => s.unattach book gear.ref | none => s
  | .chooseBetween who yes no_ => Id.run do
    let some p := who.resolve s origin targets | return s
    let bind := fun op => BoundInstruction.mk slots op targets chosen
    let menu := ChoiceMenu.mk [(true, .instructions [bind yes]), (false, .instructions [bind no_])]
    return {s with resolutionPrompt := some ⟨p,.instructionChoice (.yesNo menu),origin,[]⟩}
  | .byPlayer who one two => match who.resolve s origin targets with
    | some .one => one.apply book s origin targets chosen
    | some .two => two.apply book s origin targets chosen
    | none => s
  | .chooseSubtype who family recipient => Id.run do
    let some p := who.resolve s origin targets | return s
    let some o := recipient.live? s origin targets | return s
    return {s with resolutionPrompt := some ⟨p,.subtype family o.ref,origin,[]⟩}
  | .chooseCardName who test recipient => Id.run do
    let some p := who.resolve s origin targets | return s
    let some o := recipient.live? s origin targets | return s
    let options := book.cardNameChoices test
    if options.isEmpty then return s
    return {s with resolutionPrompt := some ⟨p,.cardName test options (.remember o.ref),origin,[]⟩}
  | .sequence first second =>
    let st := s.observeTransition (first.apply book s origin targets chosen)
    if st.outcome.isSome then st else match st.resolutionPrompt with
      | some prompt => {st with resolutionPrompt := some {prompt with remaining := prompt.remaining ++ [⟨slots,second,targets,chosen⟩]}}
      | none => second.apply book st origin targets chosen
  | .ifPaysCost who requirement cost paid declined => Id.run do
    let some p := who.resolve s origin targets | return declined.apply book s origin targets chosen
    let some bound := cost.bind? origin targets s chosen | return declined.apply book s origin targets chosen
    if requirement == .mandatory && !bound.requiresPaymentChoice then
      match bound.payFixed? book s p (some origin) with
      | some next =>
        let next := s.observeTransition next
        if next.outcome.isSome then return next
        if let some prompt := next.resolutionPrompt then
          return {next with resolutionPrompt := some {prompt with remaining := prompt.remaining ++ [⟨slots,paid,targets,chosen⟩]}}
        if next.drawChoice.isSome then return next.awaitDrawChoice origin [⟨slots,paid,targets,chosen⟩]
        return paid.apply book next origin targets chosen
      | none => return declined.apply book s origin targets chosen
    if let .mill recipient n := bound then
      if !s.canMill recipient n then return declined.apply book s origin targets chosen
    if let .draw recipient n := bound then
      if !s.permitsDrawCount book recipient n then return declined.apply book s origin targets chosen
    let yes := BoundInstruction.mk slots paid targets chosen
    let no := BoundInstruction.mk slots declined targets chosen
    let question := match requirement, bound with
      | .optional, .resources price _ =>
        if price.life == 0 && price.mana.symbols.isEmpty then .payMana price.mana.toCost yes no
        else .payCost requirement bound yes no
      | _, _ => ResolutionQuestion.payCost requirement bound yes no
    return {s with resolutionPrompt := some ⟨p,question,origin,[]⟩}
  | .createDamageRule rule duration =>
    if !duration.canBegin s origin then s else
    {s with damageRules := {origin := origin.sourceRef, controller := origin.controller, rule,
                            duration := duration.bindTurn s.turn} :: s.damageRules}
  | .chooseDamageSource who rule duration => Id.run do
    if !duration.canBegin s origin then return s
    let some p := who.resolve s origin targets | return s
    let options := s.damageSourceChoices book
    if options.isEmpty then return s
    return {s with resolutionPrompt := some ⟨p,.damageSource rule duration options,origin,[]⟩}
  | .divideAmong chooser amount players objects body cap => Id.run do
    let eval := fun (n : NumberExpr slots) => (n.eval s origin targets chosen).toNat
    let (minimum, maximum) := match amount with
      | .exact n => let total := eval n; (total, total)
      | .between lo hi => (eval lo, eval hi)
    let people := (players.toList.flatMap (fun ps => ps.players s origin targets)).map Target.player
    let refs := objects.toList.flatMap fun os => os.refs s origin targets
    let options := (people ++ (refs.filter (s.board.lookup · |>.isSome)).map Target.object).eraseDups
    let some p := chooser.resolve s origin targets | return s
    if options.isEmpty || maximum == 0 || cap == some 0 || maximum < minimum then
      return body.apply book s origin (targets.bindDivision [] rfl) chosen
    let offer : DivisionOffer := ⟨options,minimum,maximum,cap⟩
    return {s with resolutionPrompt := some ⟨p,.divide offer ⟨slots,body,targets,chosen⟩,origin,[]⟩}
  | .distribute what recipients =>
    let members := recipients.read targets
    match what with
    | .damage =>
      let source := origin.currentOrLastSource? s
      Qedh.dealDamage book s (members.map fun (t,n) => ⟨origin.sourceRef,source,t,n,false⟩)
    | .counters kind =>
      let requests := members.filterMap fun (t,n) => match t with
        | .object r => some (CounterRequest.mk (.object r) kind n (some origin.controller) true)
        | .player p => some ⟨.player p,kind,n,some origin.controller,true⟩
        | .ability _ => none
      changeCounterBatch book s.board s requests
  | .dealDamage primary simultaneous excessTo =>
    let others := simultaneous.filterMap (·.event? s origin targets chosen)
    let events := match primary.event? s origin targets chosen with
      | none => others
      | some e => match excessTo.bind (·.resolve s origin targets) with
        | some t => redirectExcess s.board e others t
        | none => e :: others
    Qedh.dealDamage book s events
  | .damagePlayer who amount => match who.resolve s origin targets with
    | some p => damageRecipient book s origin (.player p) amount
    | none => s
  | .sacrifice objects actorExpr => match actorExpr.resolve s origin targets with
    | some p => sacrificeDuringResolution book s origin p (objects.refs s origin targets)
    | none => s
  | .winGame who alsoLosing =>
    let losers := (alsoLosing.map (·.players s origin targets)).getD []
    { s with outcome := s.board.effectOutcome book losers (who.resolve s origin targets) }
  | .loseGame who => { s with outcome := s.board.effectOutcome book (who.players s origin targets) }
  | .drawGame => { s with outcome := some .draw }
  | .changeLife who delta =>
    let board := s.board
    (who.players s origin targets).foldl (fun st p => changeLifeOn book board st origin.sourceRef p delta) s
  | .adjustLife who how amount =>
    Qedh.adjustLife book s origin.sourceRef (who.players s origin targets) how (amount.eval s origin targets chosen)
  | .setLife who amount => Qedh.adjustLife book s origin.sourceRef (who.players s origin targets) .set amount
  | .redistributeLife chooser affected => Id.run do
    let some p := chooser.resolve s origin targets | return s
    let players := (affected.players s origin targets).eraseDups
    if (players.map s.life.get).eraseDups.length ≤ 1 then return s
    return {s with resolutionPrompt := some ⟨p,.redistributeLife players,origin,[]⟩}
  | .exchange what => what.perform book s origin targets
  | .givePlayerCounters who kind n => changeCounterBatch book s.board s
      ((who.players s origin targets).map fun p => ⟨.player p,kind,n,some origin.controller,true⟩)
  | .addManaSymbol who symbol => Id.run do
    let some p := who.resolve s origin targets | return s
    let x := origin.announcedX
    match manaOutputs symbol x with
    | [units] => return {s with mana := s.mana.set p (units ++ s.mana p)}
    | options => return {s with resolutionPrompt := some ⟨p,.instructionChoice (.produceMana options),origin,[]⟩}
  | .addManaAmount who mana expr =>
    let units := List.replicate (expr.eval s origin targets chosen).toNat mana
    (who.players s origin targets).foldl
      (fun st p => {st with mana := st.mana.set p (units ++ st.mana p)}) s
  | .addMana who mana => (who.players s origin targets).foldl
      (fun st p => {st with mana := st.mana.set p (mana ++ st.mana p)}) s
  | .addTappedManaType => match origin.manaTap? with
    | some (p,m) => {s with mana := s.mana.set p (m :: s.mana p)}
    | none => s
  | .transferMana fromPlayer toPlayer => Id.run do
    let some src := fromPlayer.resolve s origin targets | return s
    let some dst := toPlayer.resolve s origin targets | return s
    let emptied := s.mana.set src []
    return { s with mana := emptied.set dst (s.mana src ++ emptied dst) }
  | .returnSourceToBattlefield fromZone tapped => Id.run do
    let some o := s.board.lookup origin.sourceRef | return s
    if o.zone.kind != fromZone then return s
    return (enterDuringResolution? book s origin o.ref origin.controller tapped .resumeInstructions).getD s
  | .getEmblem who key => match book.emblems.lookup key with
    | none => s
    | some definition => (who.players s origin targets).foldl (·.giveEmblem · definition) s
  | .createNamedTokens who definition n channel => match definition.face? book with
    | some face => createTokenFaces book s (who.players s origin targets) face n (some origin) (arrivalLink := channel.bind origin.linkKey?)
    | none => s
  | .createTokenGroup who tokens => Qedh.createTokenGroup book s (who.players s origin targets) (tokens.map TokenSpec.face) (some origin)
  | .createTokensBy who spec amount channel =>
    Qedh.createTokens book s (who.players s origin targets) spec (amount.eval s origin targets chosen).toNat
      (some origin) (channel.bind origin.linkKey?)
  | .createTokenCopy who original count => match original.read targets with
    | some r => createTokenCopies book s (who.players s origin targets) r count (some origin)
    | none => s
  | .offerCardPlays who cards mode price fromZone => Id.run do
    let some p := who.resolve s origin targets | return s
    return Qedh.offerCardPlays book s origin p (cards.refs s origin targets) mode price fromZone
  | .offerCastCardCopy who original price => Id.run do
    let some p := who.resolve s origin targets | return s
    let some r := original.read targets | return s
    let some (next, copy) := createCardCopyToCast? s r p | return s
    return {next with resolutionPrompt := some ⟨p, .castCardCopy copy price, origin, []⟩}
  | .copySpell original mayChoose => match original.read targets with
    | some r => copyOrChooseTargets book s origin (.spell r) mayChoose
    | none => s
  | .copyStackObject original mayChoose => match original.read targets with
    | some id => copyOrChooseTargets book s origin id mayChoose
    | none => s
  | .putInLibrary objects position =>
    let depth := match position with
      | .bottom => LibraryPosition.bottom
      | .belowTop count => .belowTop (count.eval s origin targets chosen).toNat
    Qedh.putInLibrary book s origin depth (objects.refs s origin targets)
  | .scry who amount =>
    let count := fun p => (amount.eval s origin (targets.bindPlayer p) chosen).toNat
    beginScry book s origin (who.players s origin targets) ⟨count .one,count .two⟩
  | .shuffleLibrary who library method => Id.run do
    let some actor := who.resolve s origin targets | return s
    let some owner := library.resolve s origin targets | return s
    match method with
    | .whole => return beginShuffle book s origin actor owner []
    | .exceptFound found => return beginShuffle book s origin actor owner (found.refs s origin targets)
    | .shuffleIn group =>
      let (next,_) := moveIntoLibraries book s (group.refs s origin targets)
      return beginShuffle book next origin actor owner []
  | .putTopIntoHand who => (who.resolve s origin targets).elim s (s.putTopIntoHand ·)
  | .drawWithFollowUp who afterDraw => (drawFor book s (who.resolve s origin targets).toList 1 afterDraw).awaitDrawChoice origin
  | .endEarly part => beginEarlyEnd book s part
  | .extraTurns who count afterTurns =>
    let recipients := extraTurnRecipients s.active (who.players s origin targets) count
    if recipients.isEmpty then s else
      let r := s.currentTurnRecord
      {s with turnOrder := some {r with schedule := r.schedule.insertExtras recipients afterTurns}}
  | .skipTurns who amount => Id.run do
    let count := (amount.eval s origin targets chosen).toNat
    let players := who.players s origin targets
    if count == 0 || players.isEmpty then return s
    let record := s.currentTurnRecord
    let skips := players.foldl (fun remaining p => remaining.set p (remaining p + count)) record.skips
    return {s with turnOrder := some {record with skips}}
  | .additionalPhases who phases => s.grantPhases (who.resolve s origin targets) phases
  | .repeatPhase who phase count => s.grantPhases (who.resolve s origin targets)
      (List.replicate (count.eval s origin targets chosen).toNat phase)
  | .addBeginningSteps who where_ steps => Id.run do
    let some player := who.resolve s origin targets | return s
    let phases := s.turnPhases.insertBeginningSteps s.step (s.turn == 1) s.active player where_ steps
    return {s with turnPhases := phases}
  | .skipNextCombat who => Id.run do
    let some p := who.resolve s origin targets | return s
    return {s with turnPhases := s.currentTurnPhases.skipNext p}
  | .drawCards who n => (drawFor book s (who.players s origin targets) n).awaitDrawChoice origin
  | .drawCardsBy who amount => (drawFor book s (who.players s origin targets) (amount.eval s origin targets chosen).toNat).awaitDrawChoice origin
  | .millCards who n => (beginMill book s origin (who.players s origin targets) n).1
  | .withMilled who amount body =>
    let continuation : SelectionBody := ⟨slots,body,targets,chosen⟩
    let (next,selected) := beginMill book s origin (who.players s origin targets)
      (amount.eval s origin targets chosen).toNat (some continuation)
    if next.resolutionPrompt.isSome then next else
      body.apply book (s.observeTransition next) origin (targets.bindObjects (next.millArrivals selected)) chosen
  | .damageTarget slot amount => Id.run do
    let some t := slot.read targets | return s
    return damageRecipient book s origin t amount
  | .counterStackObject slot destination => match slot.read targets with
    | some id => Qedh.counterStackObject book s id destination (some origin)
    | none => s
  | .changeTargets slot mode optional => Id.run do
    let some id := slot.read targets | return s
    let some subject := s.targetContext.lookup id | return s
    if subject.targets.isEmpty then return s
    if !optional && (mode == .all || mode == .one) && !hasTargetChange book s subject mode then return s
    return {s with resolutionPrompt := some ⟨origin.controller, .changeTargets id mode optional subject.targets, origin, []⟩}
  | .counterSpellObject obj destination => match obj.live? s origin targets with
    | some o => counterSpell s o.ref book destination (some origin)
    | none => s
  | .counterTargetSpell slot destination => match slot.read targets with
    | some r => counterSpell s r book destination (some origin)
    | _ => s
  | .exileTarget slot => (ObjectOperation.exile (.object slot) |>.run book s origin targets).1
  | .returnToHand objects => returnToHandTogether book s (objects.refs s origin targets)
  | .exileObjects objects => exileTogether book s (objects.refs s origin targets)
  | .regeneration objects rule =>
    (objects.refs s origin targets).foldl (fun st r => st.addRegeneration r rule origin.spellOrAbilityInfo.subject) s
  | .destroyTarget slot allowed => match slot.read targets with
    | some r => destroyDuringResolution book s origin r allowed
    | _ => s
  | .goad objects =>
    (objects.refs s origin targets).foldl (fun st r => st.edit r fun c =>
      if c.place.zone c.owner == .battlefield then c.goad origin.controller else c) s
  | .requireCombatThisTurn objects rule =>
    (objects.refs s origin targets).foldl (fun st r => st.edit r fun c =>
      if c.place.zone c.owner == .battlefield then
        {c with combatEffects := .thisTurn origin.controller rule :: c.combatEffects}
      else c) s
  | .reselectDefenders who objects optional => Id.run do
    let some chooser := who.resolve s origin targets | return s
    let eligible := objects.refs s origin targets
    let creatures := s.attackingCreatures.filter eligible.contains
    if creatures.isEmpty then return s
    return {s with resolutionPrompt := some ⟨chooser,.reselectDefenders creatures optional,origin,[]⟩}
  | .assignAttacker operand destination => Id.run do
    let some o := operand.live? s origin targets | return s
    match s.entryAttackOptions s.board o.ref (destination.request s origin targets) with
    | [] => return s
    | [t] => return (s.assignAttack? o.ref t).getD s
    | options => return {s with resolutionPrompt := some ⟨s.active,.entryDefender options o.ref .existing,origin,[]⟩}
  | .assignBlocks blockers attackers =>
    let opponents := attackers.refs s origin targets
    let pairs := (blockers.refs s origin targets).flatMap fun b => opponents.map (Block.mk b)
    s.assignBlocks book pairs
  | .becomeUnblocked attackers =>
    let live := (attackers.refs s origin targets).filter s.attackingCreatures.contains
    {s with toCombatState := s.markUnblocked live}
  | .becomeBlocked creature => Id.run do
    let some o := creature.live? s origin targets | return s
    return s.becomeBlocked book o.ref
  | .removeFromCombat objects => {s with toCombatState := s.remove (objects.refs s origin targets)}
  | .multiplyStats creatures axes factor duration =>
    let bonuses := s.board.statBonuses (creatures.refs s origin targets) axes factor
    applyContinuousGroups s origin duration (bonuses.map fun (r, pt) => ([r], [(.ptModify, .addStats pt)]))
  | .doubleCounters recipients kind =>
    let board := s.board
    let holders := match recipients with
      | .players which => (which.players s origin targets).map CounterHolder.player
      | .permanents which => (which.refs s origin targets).filterMap fun r => do
        guard ((board.lookup r).any (·.zone == .battlefield))
        return CounterHolder.object r
    changeCounterBatch book board s (s.doubleCounterRequests origin.controller holders kind)
  | .continuous objects change additional duration =>
    let refs := objects.refs s origin targets
    let value := fun (n : NumberExpr slots) => n.eval s origin targets chosen
    applyContinuous s origin refs (ResolvingChange.components (change :: additional) value origin.controller) duration
  | .becomePlotted objects => (objects.refs s origin targets).foldl State.markPlotted s
  | .playLand who land optional => Id.run do
    let some p := who.resolve s origin targets | return s
    let some r := land.read targets | return s
    let some o := s.board.lookup r | return s
    let some played := playLandFrom? book ⟨s,s.board,p⟩ o (.resolving origin) | return s
    if optional then return {s with resolutionPrompt := some ⟨p,.playLand r,origin,[]⟩}
    return played
  | .becomeCopy objects original duration => Id.run do
    let some r := original.read targets | return s
    let some face := s.copiableFace? r | return s
    return applyContinuous s origin (objects.refs s origin targets) [(.copy,.copyFace face)] duration
  | .nextUntap who rule among => Id.run do
    let some p := who.resolve s origin targets | return s
    let rule := match among with
      | none => rule
      | some selection => {rule with objects := .both rule.objects (.refs (selection.refs s origin targets))}
    return {s with nextUntapRules := s.nextUntapRules.set p (rule :: s.nextUntapRules p)}
  | .tapObjects objects => s.tapObjects (objects.refs s origin targets)
  | .untapObjects objects => Qedh.untapObjects book s (objects.refs s origin targets)
  | .sticker who fromObject dest kind optional onPlaced => Id.run do
    let some p := who.resolve s origin targets | return s
    let some obj := dest.live? s origin targets | return s
    let src := fromObject.bind (·.live? s origin targets)
    if fromObject.isSome && src.isNone then return s
    let task : StickerTask := ⟨p,obj.ref,src.map Object.ref,kind,optional⟩
    return task.prompt book s origin ⟨slots,onPlaced,targets,none⟩
  | .moveCounters fromObject toObject which => Id.run do
    let some src := fromObject.live? s origin targets | return s
    let some dst := toObject.live? s origin targets | return s
    let b := s.board
    return changeCounterBatch book b s (moveCounterRequests book s b origin.controller src.ref dst.ref which)
  | .copyCounters fromObject toObject which => Id.run do
    let some dst := toObject.live? s origin targets | return s
    let cs := match fromObject with
      | .source => ((origin.currentOrLastSource? s).map (·.card.counters)).getD []
      | .target slot => ((slot.read targets).bind s.board.lookup |>.map (·.card.counters)).getD []
      | .departed => match origin with
        | .ability a => match a.ability.origin with | .trigger _ (.leftBattlefield _ _ cs) _ | .trigger _ (.sacrificed _ _ _ cs) _ => cs | _ => []
        | _ => []
    return changeCounterBatch book s.board s (counterRequestsFrom origin.controller dst.ref cs which)
  | .removeCounters fromObject which => Id.run do
    let some obj := fromObject.live? s origin targets | return s
    let reqs := counterRequestsFrom origin.controller obj.ref obj.card.counters which
    return changeCounterBatch book s.board s (reqs.map fun req => {req with delta := -req.delta})
  | .putCountersBy objects kind expr => (objects.placeCounters book s origin targets chosen kind expr).1
  | .withCountersPlaced objects kind expr body =>
    let (next, receipts) := objects.placeCounters book s origin targets chosen kind expr
    let changed := receipts.filterMap fun receipt => do
      let .object r := receipt.holder | none
      guard (receipt.kind == kind && receipt.after > receipt.before)
      return r
    body.apply book (s.observeTransition next) origin (targets.bindObjects changed) chosen

end Qedh
