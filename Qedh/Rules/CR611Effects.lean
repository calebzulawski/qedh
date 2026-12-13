import Qedh.Rules.CR611Continuous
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
import Qedh.Rules.CR701Surveil
import Qedh.Rules.CR701Explore
import Qedh.Rules.CR701Amass
import Qedh.Rules.CR701Proliferate
import Qedh.Rules.CR701Bolster
import Qedh.Rules.CR702Evolve
import Qedh.Rules.CR701Connive
import Qedh.Rules.CR701Search
import Qedh.Rules.CR701Shuffle
import Qedh.Rules.CR701Attach
import Qedh.Rules.CR701Exchange
import Qedh.Rules.CR701Fight
import Qedh.Rules.CR701Double
import Qedh.Rules.CR701Actions
import Qedh.Rules.CR701Play
import Qedh.Rules.CR709DoorActions
import Qedh.Rules.CR702Phasing
import Qedh.Rules.CR509AssignedBlocks
import Qedh.Rules.CR508Reselection
import Qedh.Rules.CR700Piles
import Qedh.Rules.CR400BatchMoves
import Qedh.Rules.CR107NumberChoices

namespace Qedh

private def offerRoomDoor [DecidableEq α] (book : Rulebook α) (s : State α)
    (origin : StackObject α) (who : Player) (room : Object α) (change : DoorChange) : State α :=
  match room.roomDoorOptions change with
  | [] => s
  | [door] => (s.changeRoomDoor? book who room.ref change door).getD s
  | doors =>
    let menu := ChoiceMenu.mk (doors.map fun door => (door, ChoiceContinuation.changeDoor room.ref change door))
    {s with resolutionPrompt := some ⟨who, .instructionChoice (.door menu), origin, []⟩}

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
  | .wholeZone zone => s.board.zoneCards (zone.eval origin.controller)
  | .cardsIn zone whose condition =>
    let b := s.board
    ((whose.resolve s origin targets).toList.flatMap (fun p => b.inZone (zone.ofPlayer p))).filterMap fun o =>
      if o.card.kind == .card && condition.matches b o then some o.ref else none
  | .topOfLibrary whose count =>
    ((whose.resolve s origin targets).map fun p => (s.library p).take (count.eval s origin targets).toNat).getD []
  | .pile groups index otherPiles =>
    let n := index.eval s origin targets
    if n < 0 then []
    else (pilesAt (groups.read targets) n.toNat otherPiles).filter (s.board.lookup · |>.isSome)
  | .attacking => s.attackingCreatures
  | .blockedBy which sole => (live which).flatMap (s.attackersBlockedBy · sole)
  | .dividedObjects group =>
    let board := s.board
    (group.read targets).filterMap fun
      | (.object r, _) => (board.lookup r).map Object.ref
      | _ => none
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
  | .creaturesWithLeastToughness who =>
    (who.resolve s origin targets).elim [] s.board.creaturesWithLeastToughness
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

/-- CR 701.44c. Keep explicitly named identities for an action that can
consult last known information. Dynamic selections still use the current board. -/
private def ObjectSelection.permanentActionRefs (which : ObjectSelection slots) (s : State α)
    (origin : StackObject α) (targets : TargetBindings slots) : List Ref :=
  match which with
  | .source => [origin.sourceRef]
  | .one object => ((object.reference? s origin targets).map (·.ref)).toList
  | .target slot => (slot.read targets).toList
  | .bound group => group.read targets
  | .dividedObjects group => (group.read targets).filterMap fun
    | (.object r, _) => some r
    | _ => none
  | .tappedForCost => match origin with
    | .ability a => a.ability.costTaps
    | .spell _ => []
  | .eventArrivals => match origin with
    | .ability a => match a.ability.origin with
      | .trigger _ event _ => event.publicArrivals
      | _ => []
    | .spell _ => []
  | _ => which.refs s origin targets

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

private def counterTransferRequests [DecidableEq α] (book : Rulebook α) (s : State α) (board : Board α)
    (origin : StackObject α) (targets : TargetBindings slots) (fromObject toObject : ObjectOperand slots)
    (which : CounterSelection) : List CounterRequest := Id.run do
  let some src := (fromObject.reference? s origin targets).bind (·.live? board) | return []
  let some dst := (toObject.reference? s origin targets).bind (·.live? board) | return []
  return moveCounterRequests book s board origin.controller src.ref dst.ref which

private def ObjectSelection.counterPlacements [DecidableEq α] (objects : ObjectSelection slots)
    (s : State α) (origin : StackObject α) (targets : TargetBindings slots)
    (chosen : Option StickerId) (kind : CounterKind) (expr : NumberExpr slots) : List CounterRequest :=
  let amount := (expr.eval s origin targets chosen).toNat
  (objects.refs s origin targets).eraseDups.map fun r =>
    CounterRequest.mk (.object r) kind amount (some origin.controller) true

private def State.offerInstruction [DecidableEq α] (s : State α) (origin : StackObject α)
    (yes : BoundInstruction) : State α :=
  let choices : ChoiceMenu Bool := ⟨[(true,.instructions [yes]),(false,.instructions [])]⟩
  {s with resolutionPrompt := some ⟨origin.controller,.instructionChoice (.yesNo choices),origin,[]⟩}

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
  dealDamage book s [⟨origin.sourceRef,origin.currentOrLastSource? s,t,amount,false⟩] (some origin)

private def startDamageRule [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (rule : DamageRule) (duration : Duration) (sourceChooser : Option Player := none) : State α :=
  if !duration.canBegin s origin then s else
  match sourceChooser with
  | none =>
    let effect : ActiveDamageRule := {
      origin := origin.sourceRef, controller := origin.controller, rule, duration := duration.bindTurn s.turn}
    {s with damageRules := effect :: s.damageRules}
  | some p =>
    let options := s.damageSourceChoices book
    if options.isEmpty then s else
      {s with resolutionPrompt := some ⟨p,.damageSource rule duration options,origin,[]⟩}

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
      let reordered := if destination == .ownersLibrary && o.zone == .library o.card.owner then
        moved.renewReorderedLibraryCards o.card.owner (s.library o.card.owner) [o.ref]
        else moved
      let after := recordDeparture book s.board reordered o.ref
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
  | .reflexive action event whenOccurs newTargets body divisionTotals => Id.run do
    let some source := origin.currentOrLastSource? s | return action.apply book s origin targets chosen
    let scope : ReflexiveScope α := ⟨origin.id, source, origin.controller, event, whenOccurs, []⟩
    let next := action.apply book {s with reflexiveScopes := scope :: s.reflexiveScopes}
      origin targets chosen
    if next.outcome.isSome then return next
    if let some prompt := next.resolutionPrompt then
      let finish : BoundInstruction := ⟨slots, .finishReflexive newTargets body divisionTotals, targets, chosen⟩
      return {next with resolutionPrompt := some {prompt with remaining := prompt.remaining ++ [finish]}}
    return next.finishReflexive origin
      {targetSlots := newTargets, divisionTotals, instructions := [.withCaptured slots targets body]}
  | .finishReflexive newTargets body divisionTotals =>
    s.finishReflexive origin
      {targetSlots := newTargets, divisionTotals, instructions := [.withCaptured slots targets body]}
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
  | .withInspection access objects body => Id.run do
    let (publicly, who) := match access with
      | .reveal who => (true, who)
      | .look who => (false, who)
    let some p := who.resolve s origin targets | return s
    let board := s.board
    let refs := (objects.refs s origin targets).eraseDups.filter fun r =>
      (board.lookup r).any (·.card.kind == .card)
    let env := targets.bindObjects refs
    if refs.isEmpty then return body.apply book s origin env chosen
    let audience := if publicly then InspectionAudience.everyone else .player p
    let (shown, id) := beginInspection book s origin.id audience p refs
    let next := body.apply book shown origin env chosen
    if next.outcome.isSome then return next.finishInspection id
    if let some prompt := next.resolutionPrompt then
      let finish : BoundInstruction := ⟨[], .finishInspection id, ⟨[], rfl⟩, none⟩
      return {next with resolutionPrompt := some {prompt with remaining := prompt.remaining ++ [finish]}}
    return next.finishInspection id
  | .finishInspection id => s.finishInspection id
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
    | .optionalOne who =>
      let some p := who.resolve s origin targets | return run []
      if refs.isEmpty then return run []
      let yes : BoundInstruction := ⟨slots,.withSelection objects (.chooseOne who) body,targets,chosen⟩
      let continuation : SelectionBody := ⟨slots,body,targets,chosen⟩
      let no := continuation.bind []
      let menu : ChoiceMenu Bool := ⟨[(true,.instructions [yes]),(false,.instructions [no])]⟩
      return {s with resolutionPrompt := some ⟨p,.instructionChoice (.yesNo menu),origin,[]⟩}
  | .divideIntoPiles objects chooser count body membership => Id.run do
    let some p := chooser.resolve s origin targets | return s
    let offer : PileOffer := ⟨(objects.refs s origin targets).eraseDups, (count.eval s origin targets chosen).toNat, membership⟩
    unless offer.possible do return s
    return {s with resolutionPrompt := some ⟨p,.instructionChoice (.piles offer ⟨slots,body,targets,chosen⟩),origin,[]⟩}
  | .choosePile groups chooser body => Id.run do
    let some p := chooser.resolve s origin targets | return s
    let offer : NumberOffer := .pile (groups.read targets)
    unless offer.possible do return s
    return {s with resolutionPrompt := some ⟨p,.instructionChoice (.number offer ⟨slots,body,targets,chosen⟩),origin,[]⟩}
  | .chooseNumber chooser minimum maximum body => Id.run do
    let some p := chooser.resolve s origin targets | return s
    let nat := fun value => (value.eval s origin targets chosen).toNat
    let offer : NumberOffer := .range (nat minimum) (maximum.map nat)
    unless offer.possible do return s
    return {s with resolutionPrompt := some ⟨p,.instructionChoice (.number offer ⟨slots,body,targets,chosen⟩),origin,[]⟩}
  | .discardCards objects => discardDuringResolution book s origin (objects.refs s origin targets)
  | .discardCard card => ((card.live? s origin targets).map fun o => s.discardCard o.ref book).getD s
  | .withResult operation body =>
    let (moved, result) := operation.run book s origin targets
    body.apply book (s.observeGameTransition moved book) origin (targets.bindObject result) chosen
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
    let options := ((recipients.filterMap (fun who => who.resolve s origin targets)).filter
      (fun host => source.canAttach s.board host false s.playerProtections)).eraseDups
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
  | .chooseColor who white blue black red green artifacts offerArtifacts => Id.run do
    let some p := who.resolve s origin targets | return s
    let choices := ColorChoice.colors ++ (if offerArtifacts then [.artifacts] else [])
    let branch : ColorChoice → Instruction slots
      | .color .white => white | .color .blue => blue | .color .black => black
      | .color .red => red | .color .green => green | .artifacts => artifacts
    let menu := ChoiceMenu.mk (choices.map fun answer => (answer, .instructions [⟨slots,branch answer,targets,chosen⟩]))
    return {s with resolutionPrompt := some ⟨p,.color choices (.instructions menu),origin,[]⟩}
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
    let st := s.observeGameTransition (first.apply book s origin targets chosen) book
    if st.outcome.isSome then st else match st.resolutionPrompt with
      | some prompt => {st with resolutionPrompt := some {prompt with remaining := prompt.remaining ++ [⟨slots,second,targets,chosen⟩]}}
      | none => second.apply book st origin targets chosen
  | .recordReflexivePayment payer paid => s.recordReflexivePayment origin.id payer paid
  | .ifPaysCost who requirement cost paid declined observePayment => Id.run do
    let payer := who.resolve s origin targets
    let observe := fun (st : State α) didPay =>
      if observePayment then st.recordReflexivePayment origin.id payer didPay else st
    let some p := payer | return declined.apply book (observe s false) origin targets chosen
    let some bound := cost.bind? origin targets s chosen |
      return declined.apply book (observe s false) origin targets chosen
    let didPay := cost.hasPayments origin targets s chosen
    let bindBranch := fun (body : Instruction slots) (paid : Bool) =>
      let op := if observePayment then .sequence (.recordReflexivePayment payer paid) body else body
      BoundInstruction.mk slots op targets chosen
    let yes := bindBranch paid didPay
    let no := bindBranch declined false
    if requirement == .mandatory && !bound.requiresPaymentChoice then
      match bound.payFixed? book s p (some origin) with
      | some next =>
        let next := s.observeGameTransition next book
        if next.outcome.isSome then return next
        if let some prompt := next.resolutionPrompt then
          return {next with resolutionPrompt := some {prompt with remaining := prompt.remaining ++ [yes]}}
        if next.drawChoice.isSome then return next.awaitDrawChoice origin [yes]
        return paid.apply book (observe next didPay) origin targets chosen
      | none => return declined.apply book (observe s false) origin targets chosen
    if let .mill recipient n := bound then
      if !s.canMill recipient n then return declined.apply book (observe s false) origin targets chosen
    if let .draw recipient n := bound then
      if !s.permitsDrawCount book recipient n then return declined.apply book (observe s false) origin targets chosen
    let question := match requirement, bound with
      | .optional, .resources price _ =>
        if price.life == 0 && price.mana.symbols.isEmpty then .payMana price.mana.toCost yes no
        else .payCost requirement bound yes no
      | _, _ => ResolutionQuestion.payCost requirement bound yes no
    return {s with resolutionPrompt := some ⟨p,question,origin,[]⟩}
  | .createDamageRule rule duration => startDamageRule book s origin rule duration
  | .grantPlayerProtection who quality duration => Id.run do
    if !duration.canBegin s origin then return s
    let some p := who.resolve s origin targets | return s
    let values := match origin.currentOrLastSource? s with
      | some source => quality.forCard source.card origin.abilityLink?
      | none => match quality with | .chosenName | .chosenColor _ => [] | other => [other]
    let grants := values.map fun q =>
      PlayerProtection.mk p origin.sourceRef origin.controller q (duration.bindTurn s.turn)
    return {s with playerProtections := grants ++ s.playerProtections}
  | .ifCondition condition body =>
    if RuleCondition.holds s origin targets book condition then body.apply book s origin targets chosen else s
  | .createDamageShield recipients amount duration => Id.run do
    if amount == 0 || !duration.canBegin s origin then return s
    let affected := match recipients with
      | .one target => (target.resolve s origin targets).toList
      | .several (.players who) => (who.players s origin targets).map Target.player
      | .several (.permanents objects) => (objects.refs s origin targets).map Target.object
    let shields := affected.eraseDups.map fun target => ({
      origin := origin.sourceRef, controller := origin.controller, rule := ⟨.preventUpTo amount,{}⟩,
      duration := duration.bindTurn s.turn, recipient := some target} : ActiveDamageRule)
    return {s with damageRules := shields ++ s.damageRules}
  | .chooseDamageSource who rule duration => Id.run do
    let some p := who.resolve s origin targets | return s
    return startDamageRule book s origin rule duration (some p)
  | .redirectDamage pattern destination amount duration sourceChooser => Id.run do
    let some target := destination.resolve s origin targets | return s
    let some chooser := sourceChooser.mapM (·.resolve s origin targets) | return s
    return startDamageRule book s origin ⟨.redirect (.fixed target) amount,pattern⟩ duration chooser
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
      Qedh.dealDamage book s (members.map fun (t,n) => ⟨origin.sourceRef,source,t,n,false⟩) (some origin)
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
    Qedh.dealDamage book s events (some origin)
  | .fight first second => fightDuringResolution book s origin targets first second
  | .changeFace objects action => changeFaces book s origin (objects.refs s origin targets) action
  | .setDayNight designation => s.setDayNight book designation
  | .damagePlayer who amount => match who.resolve s origin targets with
    | some p => damageRecipient book s origin (.player p) amount
    | none => s
  | .damageEach objects amount players =>
    let recipients := (objects.refs s origin targets).eraseDups.map Target.object ++
      (players.toList.flatMap (·.players s origin targets)).eraseDups.map Target.player
    let n := (amount.eval s origin targets chosen).toNat
    let source := origin.currentOrLastSource? s
    Qedh.dealDamage book s (recipients.map (fun t => ⟨origin.sourceRef,source,t,n,false⟩)) (some origin)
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
  | .createTokenCopyOf who original count => match original.live? s origin targets with
    | some o => createTokenCopies book s (who.players s origin targets) o.ref count (some origin)
    | none => s
  | .offerCardPlays who cards mode price fromZone castEffect => Id.run do
    let some p := who.resolve s origin targets | return s
    return Qedh.offerCardPlays book s origin p (cards.refs s origin targets) mode price fromZone castEffect
  | .offerCastCardCopy who original price => Id.run do
    let some p := who.resolve s origin targets | return s
    let some r := original.read targets | return s
    let some (next, copy) := createCardCopyToCast? s r p | return s
    let some o := next.board.lookup copy | return s
    let faces := (o.castFaceCandidates p).filter fun face => face != .front || spellType o.values.face
    if faces.isEmpty then return next
    return {next with resolutionPrompt := some ⟨p, .castCardCopy copy price faces, origin, []⟩}
  | .copySpell original mayChoose => match original.read targets with
    | some r => copyOrChooseTargets book s origin (.spell r) mayChoose
    | none => s
  | .copyStackObject original mayChoose => match original.read targets with
    | some id => copyOrChooseTargets book s origin id mayChoose
    | none => s
  | .copyTriggeringSpell count mayChoose => Id.run do
    let .ability entry := origin | return s
    let some source := entry.triggeringSpellCopy? s | return s
    return source.copyOrChooseTargets book s origin (count.eval s origin targets chosen).toNat mayChoose
  | .putInLibrary objects position =>
    let depth := match position with
      | .bottom => LibraryPosition.bottom
      | .belowTop count => .belowTop (count.eval s origin targets chosen).toNat
    let requests := (objects.refs s origin targets).map (·, Place.library)
    (startZoneMoves book s origin requests depth ⟨slots, .nothing, targets, chosen⟩).1
  | .scry who amount =>
    let count := fun p => (amount.eval s origin (targets.bindPlayer p) chosen).toNat
    beginScry book s origin (who.players s origin targets) ⟨count .one,count .two⟩
  | .withSurveilled who amount body =>
    let count := fun p => (amount.eval s origin (targets.bindPlayer p) chosen).toNat
    let (next, arrived) := beginSurveil book s origin (who.players s origin targets)
      ⟨count .one,count .two⟩ ⟨slots,body,targets,chosen⟩
    if next.resolutionPrompt.isSome || next.outcome.isSome then next
    else body.apply book (s.observeGameTransition next book) origin (targets.bindObjects arrived) chosen
  | .continueSurveil paid remaining body =>
    let (next, arrived) := prepareSurveil book s origin ⟨slots,body,targets,chosen⟩ paid remaining
    if next.resolutionPrompt.isSome || next.outcome.isSome then next
    else body.apply book (s.observeGameTransition next book) origin (targets.bindObjects arrived) chosen
  | .explore objects => beginExplore book s origin (objects.permanentActionRefs s origin targets)
  | .exploreNext object remaining => chooseExplorer book s origin object remaining
  | .finishExplore event inspection bury remaining =>
    finishExploreChoice book s origin event inspection bury remaining
  | .withAmassed who subtype expr body => Id.run do
    let some player := who.resolve s origin targets | return body.apply book s origin (targets.bindObject none) chosen
    let action : AmassAction := ⟨player,subtype,(expr.eval s origin targets chosen).toNat⟩
    let (next, army) := beginAmass book s origin action ⟨slots,body,targets,chosen⟩
    if next.resolutionPrompt.isSome || next.outcome.isSome then return next
    return body.apply book next origin (targets.bindObject army) chosen
  | .chooseAmassArmy action body =>
    let (next, army) := chooseAmassedArmy book s origin action ⟨slots,body,targets,chosen⟩
    if next.resolutionPrompt.isSome || next.outcome.isSome then next else
      body.apply book next origin (targets.bindObject army) chosen
  | .finishAmass action chosenArmy body =>
    let (next, army) := completeAmass book s origin action (some chosenArmy)
    body.apply book next origin (targets.bindObject army) chosen
  | .proliferate who => (who.resolve s origin targets).elim s (beginProliferate book s origin)
  | .finishProliferate player holders => Qedh.finishProliferate book s player (holders.read targets)
  | .connive objects count => beginConnive book s origin (objects.permanentActionRefs s origin targets)
    (count.eval s origin targets chosen).toNat
  | .conniveNext permanent count remaining => chooseConniver book s origin permanent count remaining
  | .conniveDiscard pending => conniveAfterDraw book s origin pending
  | .conniveSelected pending cards => conniveWithSelectedCards book s origin pending (cards.read targets)
  | .finishConnive pending nonlands => conniveAfterOrderedDiscard book s origin pending (nonlands.read targets).toNat
  | .shuffleLibrary who library method => Id.run do
    let some actor := who.resolve s origin targets | return s
    let some owner := library.resolve s origin targets | return s
    match method with
    | .whole => return beginShuffle book s origin actor owner []
    | .exceptFound found => return beginShuffle book s origin actor owner (found.refs s origin targets)
    | .shuffleIn group =>
      let (next,_) := moveIntoLibraries book s (group.refs s origin targets)
      return beginShuffle book next origin actor owner []
  | .putTopIntoHand who => (who.resolve s origin targets).elim s (s.putTopIntoHandRecording book ·)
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
      body.apply book (s.observeGameTransition next book) origin (targets.bindObjects (next.millArrivals selected)) chosen
  | .damageTarget slot amount => Id.run do
    let some t := slot.read targets | return s
    return damageRecipient book s origin t amount
  | .counterStackObject slot destination => match slot.read targets with
    | some id => Qedh.counterStackObject book s id destination (some origin)
    | none => s
  | .counterTargetingObject destination => match origin with
    | .ability entry => match entry.ability.origin.targetingObject? with
      | some id => Qedh.counterStackObject book s id destination (some origin)
      | none => s
    | .spell _ => s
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
  | .withZoneMoves groups body libraryPosition =>
    let depth := match libraryPosition with
      | .bottom => LibraryPosition.bottom
      | .belowTop count => .belowTop (count.eval s origin targets chosen).toNat
    let requests := groups.flatMap fun (objects, destination) =>
      (objects.refs s origin targets).map (·, destination.place)
    let (next, arrived) := startZoneMoves book s origin requests depth ⟨slots, body, targets, chosen⟩
    if next.resolutionPrompt.isSome then next
    else body.apply book (s.observeGameTransition next book) origin (targets.bindObjects arrived) chosen
  | .returnToHand objects => returnToHandTogether book s (objects.refs s origin targets)
  | .exileObjects objects => exileTogether book s (objects.refs s origin targets)
  | .regeneration objects rule =>
    (objects.refs s origin targets).foldl (fun st r => st.addRegeneration r rule origin.spellOrAbilityInfo.subject) s
  | .destroyTarget slot allowed => match slot.read targets with
    | some r => destroyDuringResolution book s origin r allowed
    | _ => s
  | .destroyObject object allowed => match object.live? s origin targets with
    | some live => destroyDuringResolution book s origin live.ref allowed
    | none => s
  | .goad objects =>
    (objects.refs s origin targets).foldl (fun st r => st.edit r fun c =>
      if c.place.zone c.owner == .battlefield then c.goad origin.controller else c) s
  | .detain objects =>
    (objects.refs s origin targets).foldl (fun st r => st.edit r (·.detain origin.controller)) s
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
    let some values := s.copiableValues? r | return s
    let change := values.room.elim
      (values.inset.elim (.copyFace values.face) (Modification.copyInset values.face)) Modification.copyRoom
    return applyContinuous s origin (objects.refs s origin targets) [(.copy,change)] duration
  | .changeRoomDoor who room change => Id.run do
    let some p := who.resolve s origin targets | return s
    let some o := room.live? s origin targets | return s
    return offerRoomDoor book s origin p o change
  | .phaseOut objects => s.applyPhasing book (objects.refs s origin targets) []
  | .setPrepared objects prepared =>
    (objects.refs s origin targets).foldl (fun st r => st.setPreparation r prepared) s
  | .nextUntap who rule among => Id.run do
    let some p := who.resolve s origin targets | return s
    let rule := match among with
      | none => rule
      | some selection => {rule with objects := .both rule.objects (.refs (selection.refs s origin targets))}
    return {s with nextUntapRules := s.nextUntapRules.set p (rule :: s.nextUntapRules p)}
  | .tapObjects objects => s.tapObjects (objects.refs s origin targets) book
  | .untapObjects objects => Qedh.untapObjects book s (objects.refs s origin targets)
  | .sticker who fromObject dest kind optional onPlaced => Id.run do
    let some p := who.resolve s origin targets | return s
    let some obj := dest.live? s origin targets | return s
    let src := fromObject.bind (·.live? s origin targets)
    if fromObject.isSome && src.isNone then return s
    let task : StickerTask := ⟨p,obj.ref,src.map Object.ref,kind,optional⟩
    return task.prompt book s origin ⟨slots,onPlaced,targets,none⟩
  | .moveCounters fromObject toObject which =>
    let board := s.board
    changeCounterBatch book board s (counterTransferRequests book s board origin targets fromObject toObject which)
  | .mayMoveCounters fromObject toObject which => Id.run do
    let requests := counterTransferRequests book s s.board origin targets fromObject toObject which
    if requests.isEmpty then return s
    return s.offerInstruction origin ⟨slots,.moveCounters fromObject toObject which,targets,chosen⟩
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
  | .putCountersBy objects kind expr =>
    changeCounterBatch book s.board s (objects.counterPlacements s origin targets chosen kind expr)
  | .mayPutCountersBy objects kind expr => Id.run do
    let board := s.board
    let permitted := (objects.counterPlacements s origin targets chosen kind expr).any fun request =>
      (s.countersAt? request.holder).any fun counters => request.actual book board (counters.count kind) > 0
    if !permitted then return s
    return s.offerInstruction origin ⟨slots,.putCountersBy objects kind expr,targets,chosen⟩
  | .withCountersPlaced objects kind expr body =>
    let (next, receipts) := changeCounterBatchReporting book s.board s
      (objects.counterPlacements s origin targets chosen kind expr)
    let changed := receipts.filterMap fun receipt => do
      let .object r := receipt.holder | none
      guard (receipt.kind == kind && receipt.after > receipt.before)
      return r
    body.apply book (s.observeGameTransition next book) origin (targets.bindObjects changed) chosen
  | .finishEvolve receipts => Qedh.finishEvolve book s (receipts.read targets)

end Qedh
