import QedhTests.XMage.Snapshot

namespace Qedh.Tests.XMage
open Lean Cards

deriving instance FromJson for Play.Moment, Play.Destination, Play.CombatPolicy

inductive NamedTarget | player (who : Player) | card (name : String)
  deriving FromJson, DecidableEq, Repr

structure NamedAttack where
  creature : String
  defender : NamedTarget
  deriving FromJson, DecidableEq, Repr

structure NamedBlock where
  attacker : String
  blocker : String
  deriving FromJson, DecidableEq, Repr

inductive PermanentCheck | typeAndSubtype (kind : CardType) (subtype : String) | anyColorManaAbility (present : Bool) | withoutSubtype (subtype : String)
  | tapped (value : Bool) | damage (amount : Nat) | keyword (k : Keyword) (present : Bool)
  | counters (kind : CounterKind) (count : Nat) | stats (power toughness : Int)
  | hasColor (color : Color) (present : Bool)
  deriving FromJson, DecidableEq, Repr

inductive MoveSpec where
  | exact (move : Move)
  | activateText (actor : Player) (cue : String) (targets : List NamedTarget) (divisions : List TargetDivision := [])
      (tappedForCost : List String := [])
  | activateTapDamage (actor : Player) (amount : Nat) (target : Player)
  | equip (actor : Player) (generic : Nat) (target : String)
  | activateLifeDraw (actor : Player) (life : Nat)
  | playLand (actor : Player) (card : String)
  | cast (actor : Player) (card : String) (target : Option NamedTarget) (x := 0) (modes : ModeChoices := []) (furtherTargets : List NamedTarget := []) (targetCounts : List Nat := []) (divisions : List TargetDivision := [])
  deriving FromJson, DecidableEq, Repr

private def decodeMoveSpec (j : Json) : Except String MoveSpec := fromJson? j
attribute [-instance] instFromJsonMoveSpec
instance : FromJson MoveSpec where
  fromJson? j := do
    if let .ok fields := j.getObjVal? "activateText" then
      let fields := if (fields.getObjVal? "divisions").isOk then fields else fields.setObjVal! "divisions" (.arr #[])
      let fields := if (fields.getObjVal? "tappedForCost").isOk then fields else fields.setObjVal! "tappedForCost" (.arr #[])
      return ← decodeMoveSpec (j.setObjVal! "activateText" fields)
    if let .ok fields := j.getObjVal? "cast" then
      let fields := if (fields.getObjVal? "x").isOk then fields else fields.setObjVal! "x" (toJson 0)
      let fields := if (fields.getObjVal? "modes").isOk then fields else fields.setObjVal! "modes" (.arr #[])
      let fields := if (fields.getObjVal? "furtherTargets").isOk then fields else fields.setObjVal! "furtherTargets" (.arr #[])
      let fields := if (fields.getObjVal? "targetCounts").isOk then fields else fields.setObjVal! "targetCounts" (.arr #[])
      let fields := if (fields.getObjVal? "divisions").isOk then fields else fields.setObjVal! "divisions" (.arr #[])
      return ← decodeMoveSpec (j.setObjVal! "cast" fields)
    decodeMoveSpec j

structure CombatConfirmation where
  source : Option String
  pay : Bool
  deriving FromJson, DecidableEq, Repr

inductive Command where
  | play (move : MoveSpec)
  | expectLegal (move : MoveSpec) (expected : Bool)
  | expect (observation : Expectation)
  | battle (controller protector : Player) (name : String)
  | castDefeated (time : Play.Moment) (actor : Player) (battle : String) (accept : Bool)
  | attackDefenders (actor : Player) (attacks : List NamedAttack)
  | attackers (actor : Player) (names : List String)
  | attackWithCosts (actor : Player) (name : String) (confirmations : List CombatConfirmation)
  | blockers (actor : Player) (pairs : List NamedBlock)
  | blockerAmounts (time : Play.Moment) (actor : Player) (blocker : String) (amounts : List Nat)
  | checkEquip (actor : Player) (generic : Nat) (expected : Bool)
  | checkAbilityCopy (actor : Player) (generic : Nat) (expected : Bool)
  | checkCast (actor : Player) (name : String) (expected : Bool)
  | singleManaAvailable (actor : Player) (color : Color)
  | spellOnStack (name : String)
  | chooseCopyTarget (time : Play.Moment) (actor : Player) (source : String) (target : NamedTarget)
  | formAnswer (time : Play.Moment) (actor : Player) (source : String) (stats : Stats)
      (types : List CardType) (subtype : Option String) (keyword : Option Keyword)
  | triggerModes (time : Play.Moment) (actor : Player) (source : String) (indices : List Nat)
  | triggerPlayer (time : Play.Moment) (actor : Player) (source : String) (target : Player)
  | scryAnswer (time : Play.Moment) (actor : Player) (source : String) (toBottom : List String) (firstPlaced : Option String)
  | answerDivision (deadline : Play.Moment) (actor : Player) (shares : List (NamedTarget × Nat))
  | namedAnswer (time : Play.Moment) (actor : Player) (source answer : String)
  | inspectPermanent (actor : Option Player) (name : String) (check : PermanentCheck)
  | zoneChangeCount (zone : Zone) (name : String) (permanentCount : Option Nat) (cardCount : Nat)
  | tapped (card : String) (value : Bool)
  | tappedCount (name : String) (tapped : Bool) (count : Nat)
  | advance (destination : Play.Destination) (combat : Play.CombatPolicy) (unrecordedChoices : Bool := false)
  deriving FromJson, DecidableEq, Repr

structure FixtureEmblem where
  player : Player
  card : String
  deriving FromJson

structure Script where
  source : String
  start : Json
  beginFirstTurn : Bool
  steps : List Command
  startingEmblems : List FixtureEmblem := []
  initialChecks : List Expectation := []
  deriving FromJson

structure Suite where
  total : Nat
  skipped : Nat
  ignored : Nat
  active : List Script
  cards : List String
  deriving FromJson

private def lookupCard (cards : Board α) (name : String) : Except String (Object α) :=
  match cards.filter (·.values.face.name == name) with
  | [o] => pure o
  | [] => throw s!"no matching card named {name}"
  | _ => throw s!"ambiguous reference to {name}; an explicit object reference is required"

/-- Enumerate the lengths of the declared groups as well as their members.
The finite game position bounds even a group with no printed maximum. -/
private def anyNamedCastAssignment (ctx : TargetContext α) (self : StackId) : List TargetSlot →
    (List Target → List Nat → Bool) → Bool
  | [], accept => accept [] []
  | slot :: rest, accept =>
    let domain := match slot.memberSlot with
      | .stackObject _ => ctx.candidates.filter fun t => t.stackId?.any fun id => id != self && (ctx.lookup id).isSome
      | member => ctx.candidates.filter (member.accepts ctx self)
    let visit := fun (n : Nat) (group : Bool) =>
      anyTargetAssignment (List.replicate n domain) fun members =>
        (!group || decide members.Nodup) && anyNamedCastAssignment ctx self rest fun ts counts =>
          accept (members ++ ts) (if group then n :: counts else counts)
    match slot.groupRange? with
    | none => visit 1 false
    | some range =>
      let bound := min domain.length (range.maximum.getD domain.length)
      (List.range (bound + 1)).any fun n => range.admits n && visit n true

private def hasCast [DecidableEq α] (book : Rulebook α) (v : Situation α) (card : Object α) : Bool := Id.run do
  let methods := v.castMethods book
  let announced := v.announce card.ref []
  let some spell := announced.board.lookup {card.ref with generation := card.ref.generation + 1} | return false
  let ctx := announced.game.targetContext
  let plan := CostSchedule.ofChanges ((announced.costAdjustments book .spell spell).map CostOccurrence.change)
  let declarations := methods.flatMap fun method =>
    (plan.announcements (method.price == .printed)).flatMap fun choices =>
      (method.price.symbolChoices spell.values.face.cost choices).map (method, ·)
  return (spell.values.face.modeAnnouncements book).any fun modes =>
    let bodies := spell.values.face.spellBodies book modes
    anyNamedCastAssignment ctx (.spell spell.ref) (bodies.flatMap AbilityBody.targetSlots) fun ts counts =>
      declarations.any fun (method,cost) => Id.run do
        let mut divisions := []
        if bodies.any (!·.divisionTotals.isEmpty) then
          let proposal := v.announce card.ref ts (.byAction method) cost.x (modes := modes) (targetCounts := counts)
          let some o := proposal.board.lookup spell.ref | return false
          let some rs := divisionRequirements? proposal.game (.spell o) bodies counts | return false
          let some shares := rs.mapM (fun (n,total) => TargetDivision.witness? n total) | return false
          divisions := shares
        return isLegal book v.game v.actor (.cast card.ref ts method {toCostChoices := cost, targetCounts := counts, divisions} modes)

/-- Split one attacker's power among its recipients. The checker filters
assignments for trample and simultaneous damage before a branch is visited. -/
private def distributions (r : Ref) : List Target → Nat → List (List Hit)
  | [], _ => [[]]
  | [t], n => [if n == 0 then [] else [⟨r, t, n⟩]]
  | t :: u :: rest, n => (List.range (n+1)).flatMap fun k =>
    (distributions r (u :: rest) (n-k)).map fun tail =>
      if k == 0 then tail else ⟨r, t, k⟩ :: tail

private def damageChoices (s : State α) : List Move := Id.run do
  let b := s.board
  let mut assignments : List (List Hit) := [[]]
  if let .assignBlockerDamage _ := s.window then
    for r in s.blockingCreatures do
      let some o := combatant b s.active.opponent r | continue
      if !assignsThisStep s o then continue
      let parts := distributions r ((blockedAttackers s b r).map Target.object) o.combatPower
      assignments := assignments.flatMap fun prev => parts.map (prev ++ ·)
    return assignments.map (fun hits => .act s.active.opponent (.damage hits))
  for r in s.attackingCreatures do
    let some a := combatant b s.active r | continue
    if !assignsThisStep s a then continue
    let pairs := s.blockersForDamage r
    let blockers := pairs.filterMap (fun x => (combatant b s.active.opponent x.blocker).map (Target.object ·.ref))
    let targets := if !s.wasBlocked r || a.values.face.keywords.contains .trample then
      (defendingTarget s b r).toList ++ blockers else blockers
    let parts := distributions r targets a.combatPower
    assignments := assignments.flatMap fun prev => parts.map (prev ++ ·)
  return assignments.map (fun hits => .act s.active (.damage hits))

private def orders : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (orders xs).flatMap fun order =>
    (List.range (order.length + 1)).map (fun i => order.take i ++ [x] ++ order.drop i)

/-- XMage delegates an unscripted shuffle to its game implementation. Supply
one reproducible Fisher–Yates outcome to the ordinary Lean move checker.
A search may have held cards aside, so shuffle just the free positions. -/
private def fixtureShuffle? (s : State α) (owner : Player) (seed : Nat) : Option Move := do
  let prompt ← s.resolutionPrompt
  let .shuffleOutcome library held := prompt.question | none
  guard (owner == library)
  let prior := s.library owner
  let free := prior.filter (!held.contains ·)
  let mut shuffled := free.toArray
  let mut generator := mkStdGen seed
  for i in [:free.length - 1] do
    let (j,next) := randNat generator i (free.length - 1)
    generator := next
    shuffled := shuffled.swapIfInBounds i j
  let changes := free.zip shuffled.toList
  return .shuffleOutcome (prior.map fun r => (changes.lookup r).getD r)

private def singleCardChoices (opt : SearchOptions) : List (List Ref) :=
  [] :: opt.candidates.map ([·])

private def alternativeMoves (s : State α) (seed : Nat) : Play.Decision → List Move
  | .shuffleOutcome owner => (fixtureShuffle? s owner seed).toList
  | .offerSearch p _ => [.acceptSearch p false,.acceptSearch p true]
  | .findCards p options =>
    if options.maximum ≤ 1 then
      ((singleCardChoices options).filter (fun found => decide (options.Legal found))).map (.findCards p)
    else []
  | .findCardGroups p options =>
    if options.all (·.maximum ≤ 1) then
      let allocations := options.foldr (fun opt later =>
        (singleCardChoices opt).flatMap fun found => later.map (found :: ·)) [[]]
      (allocations.filter (fun groups => decide (CombinedSearch.Legal options groups))).map (.findCardGroups p)
    else []
  | .selectObject p options => options.map (.selectObject p)
  | .chooseTokenReplacement p options => options.map (.chooseTokenReplacement p ·)
  | .damage _ => damageChoices s
  | .triggers p =>
    let mine := s.waiting.filter (·.controller == p)
    if mine.all (fun a => match a.program with | .fixed body => body.targetSlots.isEmpty | _ => false) then
      (orders (mine.map AbilityInstance.id)).flatMap fun ids =>
        let choices := ids.map fun id => match (mine.find? (·.id == id)).bind (·.delayed) with
          | some d => if d.alternatives.isEmpty then [TriggerChoice.plain id] else
              (List.range (d.alternatives.length + 1)).map fun i => {id, occurrence := some i}
          | none => [.plain id]
        (choices.foldr (fun options rest => options.flatMap fun c => rest.map (c :: ·)) [[]]).map (.stackTriggers p)
    else []
  | .stateBased batch => Id.run do
    let mut keepers : List (List Ref) := [[]]
    for a in batch do
      if let .legend _ _ members := a then
        keepers := keepers.flatMap fun prev => members.map (fun r => prev ++ [r])
    -- For each choice, enumerate same-owner graveyard orderings as well.
    let deaths := batch.filterMap fun | .die r _ => some r | _ => none
    let groups := batch.filterMap fun | .legend _ _ members => some members | _ => none
    return keepers.flatMap fun keep =>
      let removed := (groups.zip keep).flatMap fun (members,chosen) => members.erase chosen
      let slots := ((deaths ++ removed).map Ref.slot).eraseDups
      let mine := fun p => slots.filter (fun i => s.cards[i]?.any fun c =>
        c.owner == p && c.counterDestination .graveyard == .graveyard)
      (orders (mine .one)).flatMap fun as => (orders (mine .two)).map fun bs =>
        .stateBased (as ++ bs) keep
  | _ => []

private def arrivals [DecidableEq α] (book : Rulebook α) (s : State α) (dest : Play.Destination)
    (combat : Play.CombatPolicy) (explore : Bool) (budget : Nat) : Except String (List (State α)) := do
  let r := Play.advance book s dest combat budget
  match r.reason, dest with
  | .reached, _ | .gameOver _, .quiet _ => return [r.state]
  | .needsChoice d, _ =>
    unless explore do throw s!"at {repr (Play.Moment.now r.state)}: {repr r.reason}"
    let successors := ((alternativeMoves r.state budget d).filterMap (play? book r.state)).eraseDups
    if successors.isEmpty then throw s!"unhandled decision {repr d}"
    match budget with
    | 0 => throw "replay move limit"
    | n+1 =>
      return (← successors.mapM fun st => arrivals book st dest combat explore (n - r.moves.length)).flatten
  | why, _ => throw s!"at {repr (Play.Moment.now r.state)}, advancing to {repr dest}: {repr why}"
termination_by budget
decreasing_by omega

private def arrive [DecidableEq α] (book : Rulebook α) (s : State α) (dest : Play.Destination)
    (combat : Play.CombatPolicy) (explore := false) := Id.run do
  let target := match dest with
    | .atStep t | .afterStep t | .priority t _ | .quiet t => t
  let budget := 64 * (1 + (target.turn - s.turn)) + 4 * (s.cards.length + s.stack.length)
  return arrivals book s dest combat explore budget

/-- Name lookup errors identify an invalid script. A well-formed request can
still have no legal successor, including when its payment cannot be made. -/
private def equipMoves [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (generic : Nat) (hosts : List (Object α)) : List Move :=
  s.board.flatMap fun o => o.values.face.abilities.zipIdx.flatMap fun (a,i) => Id.run do
    let .attachmentActivation (.equip ..) cost := a | return []
    if o.zone != .battlefield || o.values.controller != some p || cost.mana != {generic} then return []
    return hosts.filterMap fun host => Play.prepareActivation? book s p o.ref i [.object host.ref]

/-- Several objects with the same name identify a set only when the group
selects all of them. A partial selection needs individual references. -/
private def namedCastTargets (s : State α) (p : Player) (source : Ref) (slots : List TargetSlot)
    (names : List NamedTarget) (counts : List Nat) : Except String (List Target) := do
  let ctx := {s.targetContext with proposedController := some p}
  let groups := splitTargetSlots slots names counts
  -- Ill-sized requests still go through the legalizer for negative observations.
  let parts := groups.getD [(TargetSlot.object .any, names)]
  let mut targets := []
  for (slot, members) in parts do
    let mut used := []
    for member in members do
      match member with
      | .player who => targets := .player who :: targets
      | .card name =>
        let eligible := ctx.board.filter fun o =>
          o.values.face.name == name && (if groups.isNone then slots else [slot]).any fun decl =>
            decl.memberSlot.accepts ctx (.spell source) (.object o.ref)
        let selected ← match eligible with
          | [] => lookupCard (ctx.board.filter (fun o => o.zone == .battlefield || o.zone == .stack)) name
          | [o] => pure o
          | many => do
            unless slot.groupRange?.isSome && members.count member == many.length do
              throw s!"ambiguous target named {name}"
            let some o := many.find? (!used.contains ·.ref) | throw s!"no remaining target named {name}"
            pure o
        used := selected.ref :: used
        targets := .object selected.ref :: targets
  return targets.reverse

private def MoveSpec.successor? [DecidableEq α] (book : Rulebook α) (s : State α) (spec : MoveSpec) (fixture : Bool := false) :
    Except String (Option (State α)) := do
  let fromHand := fun p name =>
    let hand := s.board.inZone (.hand p)
    if fixture then match hand.find? (fun (o : Object α) => o.values.face.name == name) with
      | some o => .ok o
      | none => .error s!"no {name} in hand"
    else lookupCard hand name
  let move ← match spec with
    | .exact m => pure (some m)
    | .activateText p cue names divisions payments => do
      let some definition := fixtureActivations.lookup cue | throw s!"unknown ability text: {cue}"
      let targets ← names.mapM fun
        | .player who => pure (Target.player who)
        | .card name => do return Target.object (← lookupCard (s.board.inZone .battlefield) name).ref
      let controlled := (s.board.inZone .battlefield).filter fun o => o.values.controller == some p
      let tappedForCost ← payments.mapM fun name => do return (← lookupCard controlled name).ref
      let candidates := s.board.flatMap fun o => o.values.face.abilities.zipIdx.filterMap fun (a,i) => do
        guard (o.controllerOrOwner == p && o.activeText? book a == some definition)
        Play.prepareActivation? book s p o.ref i targets {divisions,tappedForCost}
      match candidates with
      | [] => pure none
      | [m] => pure (some m)
      | _ => throw s!"ambiguous activation: {cue}"
    | .activateTapDamage p amount who => do
      let candidates := s.board.flatMap fun o => o.values.face.abilities.zipIdx.filterMap fun (a, i) => do
        guard (o.controllerOrOwner == p)
        let .activated cost body _ ← o.activeText? book a | none
        guard (cost == {tapSource := true} && body.targetSlots == [.anyDamageTarget])
        let [.damageTarget _ n] := body.instructions | none
        guard (n == amount)
        return Move.act p (.activate o.ref i [.player who])
      let [move] := candidates | throw "expected a unique matching tap-for-damage ability"
      pure (some move)
    | .equip p generic name => do
      let host ← lookupCard (s.board.inZone .battlefield) name
      match equipMoves book s p generic [host] with
      | [m] => pure (some m)
      | [] => pure none
      | _ => throw "ambiguous equip activation"
    | .activateLifeDraw p life => do
      let candidates := s.board.flatMap fun o => o.values.face.abilities.zipIdx.filterMap fun (a, i) => do
        guard (o.controllerOrOwner == p)
        let .activated cost body _ ← o.activeText? book a | none
        guard (cost == {life} && body.targetSlots.isEmpty)
        let some (.drawCards .controller _) := body.instructions.head? | none
        return Move.act p (.activate o.ref i [])
      let [move] := candidates | throw "expected a unique matching pay-life draw ability"
      pure (some move)
    | .playLand p name => do
      let named := s.board.filter (·.values.face.name == name)
      if !fixture && named.isEmpty then throw s!"no matching card named {name}"
      let legal := named.filter fun o => isLegal book s p (.playLand o.ref)
      if !fixture && legal.length > 1 then throw s!"ambiguous land play for {name}"
      pure (legal.head?.map fun o => .act p (.playLand o.ref))
    | .cast p name target x modes furtherTargets targetCounts divisions => do
      let card ← fromHand p name
      let slots := (card.values.face.spellBodies book modes).flatMap AbilityBody.targetSlots
      let targets ← namedCastTargets s p card.ref slots (target.toList ++ furtherTargets) targetCounts
      pure (Play.prepareCast? book s p card.ref targets (choices := {x, targetCounts, divisions}) (modes := modes))
  return move.bind (play? book s)

private def controlled (s : State α) (p : Player) :=
  (s.board.inZone .battlefield).filter (·.values.controller == some p)

/-- XMage TestPlayer.findPermanent selects the earliest matching battlefield
entry for an unindexed name. Initial fixture ties retain insertion order. -/
private def namedPermanent (cards : Board α) (name : String) (fixture : Bool) : Except String (Object α) := do
  if !fixture then return ← lookupCard cards name
  let eligible := cards.filter (·.values.face.name == name)
  let some first := (orderedBy (fun a b => a.card.position ≥ b.card.position) eligible).head?
    | throw s!"no matching permanent named {name}"
  return first

/-- The scripted player tries a declaration as a group. A lone prohibited
attack or block is declined. Every committed declaration uses the legalizer. -/
private def declare [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (choice empty : Action) (single : Bool) : Except String (State α) := do
  if let some next := play? book s (.act p choice) then return next
  if single && !isLegal book s p choice then
    if let some next := play? book s (.act p empty) then return next
  throw s!"illegal declaration {repr choice}"

/-- Interpret a queued name against the actual checked decision. A name can
identify several indistinguishable physical objects. Every matching branch
must reach all of the upstream observations. -/
private def namedSuccessors [DecidableEq α] (book : Rulebook α) (state : State α)
    (time : Play.Moment) (p : Player) (source answer : String) : Except String (List (State α)) := do
  let progress := Play.advance book state (.quiet time) .decline
  let s := progress.state
  let .needsChoice decision := progress.reason | throw "expected a pending choice"
  let fromSpell := s.resolutionPrompt.any fun prompt => match prompt.origin with
    | .spell spell => spell.values.face.hasName source | _ => false
  let named := fun r => (s.board.lookup r).any (·.values.face.hasName answer)
  let moves ← match decision with
    | .chooseCardName owner _ => do
      unless owner == p && fromSpell do throw "unexpected chooser or resolving spell"
      pure [Move.chooseCardName p answer]
    | .chooseDrawReplacement owner options => do
      unless owner == p && fromSpell do throw "unexpected chooser or draw instruction"
      pure ((options.filter (fun id => named id.source)).map (Move.chooseDrawReplacement p))
    | .chooseTokenReplacement owner options => do
      unless owner == p && fromSpell do throw "unexpected chooser or token instruction"
      pure ((options.filter (fun id => named id.source)).map (Move.chooseTokenReplacement p))
    | .stateBased [.legend owner _ members] => do
      unless owner == p do throw "unexpected legend chooser"
      pure ((members.filter named).map (fun r => Move.stateBased [] [r]))
    | _ => throw s!"unsupported named choice at {repr decision}"
  let results := (moves.filterMap (play? book s)).eraseDups
  if results.isEmpty then throw s!"no legal choice named {answer}"
  return results

/-- XMage queues amounts without naming the recipients in its test API. Verify
the remaining script for every legal association with the live attackers. -/
private def blockerAmountSuccessors [DecidableEq α] (book : Rulebook α) (state : State α)
    (time : Play.Moment) (p : Player) (blocker : String) (amounts : List Nat) : Except String (List (State α)) := do
  let progress := Play.advance book state (.quiet time) .decline
  let s := progress.state
  let .needsChoice (.damage owner) := progress.reason | throw "expected combat damage choice"
  let .assignBlockerDamage _ := s.window | throw "expected defending assignment"
  unless owner == p && Play.Moment.now s == time do throw "unexpected combat damage chooser or step"
  let b := s.board
  let [r] := s.blockingCreatures.filter (fun r => (combatant b p r).any (fun o => assignsThisStep s o &&
    o.combatPower > 0 && (blockedAttackers s b r).length > 1)) | throw "ambiguous damage queue"
  let targets := (blockedAttackers s b r).map Target.object
  unless (b.lookup r).any (·.values.face.hasName blocker) && targets.length == amounts.length do
    throw "queued amounts do not match blocking creature and opponents"
  let choices := (damageChoices s).filter fun
    | .act _ (.damage hits) _ =>
      (targets.map (assignedTo (hits.filter (·.source == r)))).mergeSort == amounts.mergeSort
    | _ => false
  let states := choices.filterMap (play? book s)
  if states.isEmpty then throw "illegal queued damage amounts"
  return states

private def announceTrigger [DecidableEq α] (book : Rulebook α) (state : State α) (time : Play.Moment)
    (p : Player) (source : String) (targets : List Target) (modes : Option (List Nat)) : Except String (State α) := do
  let progress := Play.advance book state (.quiet time) .decline
  let s := progress.state
  let .needsChoice (.triggers chooser) := progress.reason | throw "expected a trigger announcement"
  let [a] := s.waiting.filter (·.controller == p) | throw "ambiguous trigger queue"
  unless chooser == p && (s.board.lookup a.source <|> a.lastKnownSource).any (·.values.face.hasName source) do
    throw "unexpected controller or source for trigger announcement"
  let some next := play? book s (.stackTriggers p [.mk a.id targets modes]) | throw "illegal trigger announcement"
  return next

private def runCommand [DecidableEq α] (book : Rulebook α) (state : State α) (fixture : Bool) :
    Command → Except String (State α)
  | .play m => do
    let some next ← m.successor? book state fixture | throw s!"illegal move at {repr (Play.Moment.now state)}: {repr m}"
    return next
  | .expectLegal m expected => do
    let legal := (← m.successor? book state).isSome
    unless legal == expected do throw s!"expected legality {expected}, observed {legal} for {repr m}"
    return state
  | .expect e => do
    unless e.holds book state do throw s!"false observation: {repr e}"
    return state
  | .checkCast p name expected => do
    let cards := state.board.filter (·.values.face.name == name)
    let legal := cards.any (hasCast book ⟨state, state.board, p⟩)
    unless legal == expected do throw s!"expected {name} castability {expected}, observed {legal}"
    return state
  | .checkEquip p generic expected => do
    let hosts := (state.board.inZone .battlefield).filter (·.values.controller == some p)
    let legal := !(equipMoves book state p generic hosts).isEmpty
    unless legal == expected do throw s!"expected equip playability {expected}, observed {legal}"
    return state
  | .checkAbilityCopy p generic expected => do
    let ctx := state.targetContext
    let filters := [TargetSlot.stackObject (.both (.either .activated .triggered) (.controlledBy .controller))]
    let legal := ctx.board.any fun o => o.values.face.abilities.zipIdx.any fun (a,i) =>
      match o.activeText? book a with
      | some (.activated price body _) =>
        price == {mana := {generic}, tapSource := true} && body.targetSlots == filters &&
        (match body.instructions with | [.copyStackObject ..] => true | _ => false) &&
        ctx.candidates.any fun target => isLegal book state p (.activate o.ref i [target])
      | _ => false
    unless legal == expected do throw s!"expected copy activation playability {expected}, observed {legal}"
    return state
  | .singleManaAvailable p color => do
    let b := state.board
    let available := fundingSources ⟨state,b,p⟩ book
    let unit := Mana.colored color
    unless (state.mana p == [unit] && available.isEmpty) ||
        (state.mana p == [] && available.map List.eraseDups == [[unit]]) do throw "unexpected available mana"
    return state
  | .spellOnStack name => do
    unless (state.board.inZone .stack).any (·.values.face.name == name) do throw s!"missing stack spell {name}"
    return state
  | .answerDivision deadline actor shares => do
    let progress := Play.advance book state (.quiet deadline) .decline
    -- Stop at the first actual request, including an automatically forced answer.
    let earlier := progress.moves.takeWhile fun | .chooseDivision .. => false | _ => true
    let s ← if earlier.length == progress.moves.length then pure progress.state else
      match replay book state earlier with
      | some s => pure s | none => throw "failed to replay moves preceding the division"
    let .chooseDivision p offer := Play.decision s book | throw "no resolution division before the upstream stop"
    unless p == actor do throw "incorrect division chooser"
    let amounts ← shares.mapM fun (named,n) => do
      let recipient ← match named with
        | .player who => pure (.player who)
        | .card name => do
          let options := offer.options.filterMap fun | .object r => s.board.lookup r | _ => none
          pure (Target.object (← lookupCard options name).ref)
      return (recipient,n)
    let some next := play? book s (.chooseDivision p amounts) | throw "illegal division at resolution"
    return next
  | .triggerModes time p source indices => announceTrigger book state time p source [] (some indices)
  | .triggerPlayer time p source target => announceTrigger book state time p source [.player target] none
  | .scryAnswer time p source toBottom firstPlaced => do
    let progress := Play.advance book state (.quiet time) .decline
    let s := progress.state
    let .needsChoice (.scry owner refs) := progress.reason | throw "expected a scry choice"
    let some (prompt,_) := s.scryBatch? | throw "missing private scry inspection"
    let .spell spell := prompt.origin | throw "expected the resolving scry spell"
    unless owner == p && spell.values.face.name == source do throw "scry choice belongs to a different spell or player"
    let names ← refs.mapM fun r => do
      let some obj := s.board.lookup r | throw "inspected card has left the library"
      return obj.values.face.name
    unless names.length ≤ 2 && names.Nodup && toBottom.Nodup && toBottom.all names.contains do
      throw "ambiguous or ineligible named cards in two-card scry"
    let bottom := names.filter toBottom.contains
    let top := names.filter (!toBottom.contains ·)
    let (top,bottom) ← match top,bottom,firstPlaced with
      | [a,b],[],some first => do
        unless first == a || first == b do throw "unexpected card in top ordering"
        pure (if first == a then [b,a] else [a,b],[])
      | [],[a,b],some first => do
        unless first == a || first == b do throw "unexpected card in bottom ordering"
        pure ([],if first == a then [a,b] else [b,a])
      | _,_,none => do
        unless top.length ≤ 1 && bottom.length ≤ 1 do throw "missing scry order choice"
        pure (top,bottom)
      | _,_,_ => throw "unused scry order choice"
    let byName := names.zip refs
    let choice := LibrarySplit.mk (top.filterMap (byName.lookup ·)) (bottom.filterMap (byName.lookup ·))
    let some after := play? book s (.chooseScry p choice) | throw "illegal scry allocation"
    return after
  | .chooseCopyTarget time p source choice => do
    let progress := Play.advance book state (.quiet time) .decline
    let s := progress.state
    let .needsChoice (.chooseCopyTargets owner original [_]) := progress.reason | throw "expected a single copy target choice"
    let some prompt := s.resolutionPrompt | throw "missing resolution prompt"
    let .spell origin := prompt.origin | throw "expected a resolving spell"
    unless owner == p && origin.values.face.name == source do throw "copy choice belongs to a different player or spell"
    let ctx := s.targetContext
    let some copied := ctx.lookup (.spell original) | throw "original spell has left the stack"
    let some [(_, [old])] := copied.targetGroups book | throw "expected one target occurrence"
    let [slot] := (copied.bodies book).flatMap AbilityBody.targetSlots | throw "expected one target slot"
    let target ← match choice with
      | .player who => pure (.player who)
      | .card name => do
        let candidates := ctx.board.filter fun o => old == .object o.ref ||
          slot.memberSlot.accepts {ctx with proposedController := some p} (.spell ⟨s.cards.length,0⟩) (.object o.ref)
        pure (.object (← lookupCard candidates name).ref)
    let some next := play? book s (.chooseCopyTargets p [target]) | throw "illegal choice of copy target"
    return next
  | .formAnswer time p source stats types subtype keyword => do
    let progress := Play.advance book state (.quiet time) .decline
    let s := progress.state
    let .needsChoice (.chooseEntryForm owner options) := progress.reason | throw "expected an as-entry form"
    let some prompt := s.resolutionPrompt | throw "missing as-entry question"
    let .entryForm _ (.entering ref controller _ _ [] _) := prompt.question | throw "expected an initial form choice on an entering permanent"
    let .spell spell := prompt.origin | throw "expected a spell as the source of the choice"
    unless p == owner && spell.values.face.hasName source && Play.Moment.now s == time do throw "unexpected form chooser or source"
    let some prospective := prospectiveEntry? book s ref controller | throw "missing prospective entrant"
    let some entrant := prospective.board.lookup ref.next | throw "missing entering permanent"
    let candidates := options.zipIdx.filter fun (form,_) =>
      let f := ((Modification.entryForm form).apply entrant.values).face
      form.stats == stats && types.all f.types.contains && keyword.all f.keywords.contains &&
        subtype.all fun n => f.subtypes.contains (.classified .creature n)
    let [(_,i)] := candidates | throw "form description did not identify exactly one option"
    let some next := play? book s (.chooseEntryForm p i) | throw "illegal entry form"
    return next
  | .namedAnswer time p source answer => do
    let [next] ← namedSuccessors book state time p source answer | throw "name identifies several possible moves"
    return next
  | .blockerAmounts time p blocker amounts => do
    let [next] ← blockerAmountSuccessors book state time p blocker amounts | throw "amounts identify several possible moves"
    return next
  | .tappedCount name tapped count => do
    let permanents := (state.board.inZone .battlefield).filter (·.values.face.hasName name)
    unless !permanents.isEmpty && permanents.countP (·.card.tapped == tapped) == count do
      throw s!"expected {count} {name} with tapped={tapped}"
    return state
  | .tapped name value => do
    let permanents := state.board.inZone .battlefield
    if fixture then
      -- With duplicate names, XMage checks the first permanent, then the
      -- second if the first disagrees. Certify results independent of iteration order.
      let named := permanents.filter (·.values.face.hasName name)
      unless named.any (·.card.tapped == value) && named.countP (·.card.tapped != value) ≤ 1 do
        throw s!"cannot verify tapped={value} for {name} independently of battlefield order"
      return state
    let o ← lookupCard permanents name
    unless o.card.tapped == value do throw s!"{name}: expected tapped={value}, observed {o.card.tapped}"
    return state
  | .zoneChangeCount zone name permanentCount cardCount => do
    let o ← lookupCard (state.board.inZone zone) name
    unless o.card.kind == .card && o.card.generation == cardCount &&
      permanentCount.all (fun n => zone == .battlefield && o.ref.generation == n) do
      throw s!"{name}: expected card generation {cardCount} and permanent generation {permanentCount}, found {o.card.generation} and {o.ref.generation}"
    return state
  | .inspectPermanent p name check => do
    let cards := (state.board.inZone .battlefield).filter fun o => p.all (some · == o.values.controller)
    let o ← namedPermanent cards name fixture
    let ok : Bool := match check with
      | .tapped v => o.card.tapped == v
      | .damage n => o.card.damage == n
      | .counters k n => o.card.counters.count k == n
      | .withoutSubtype subtype => !o.values.face.subtypes.any (·.englishName == subtype)
      | .typeAndSubtype kind subtype => o.values.face.types.contains kind && o.values.face.subtypes.any (·.englishName == subtype)
      | .anyColorManaAbility present =>
        let colors : List Mana := [.colored .white,.colored .blue,.colored .black,.colored .red,.colored .green]
        (o.values.face.abilities.any fun
          | .tapForMana first rest => colors.all ((first :: rest).contains ·) && (first :: rest).all colors.contains
          | _ => false) == present
      | .stats p t => o.creatureStats == some ⟨p,t⟩
      | .hasColor c present => o.values.face.baseColors.contains c == present
      | .keyword k v => o.values.face.keywords.contains k == v
    unless ok do throw s!"{name}: false observation {repr check}"
    return state
  | .battle controller protector name => do
    let [o] := (controlled state controller).filter (·.values.face.hasName name)
      | throw s!"expected one {name} controlled by {repr controller}"
    unless o.values.face.types.contains .battle && o.card.protector == some protector do
      throw s!"incorrect protector for {name}"
    return state
  | .castDefeated time p name accept => do
    let progress := Play.advance book state (.afterStep time) .decline
    let .needsChoice (.castFromExile chooser card .transformed .withoutManaCost) := progress.reason
      | throw "expected the transformed-cast decision"
    unless chooser == p && (progress.state.board.lookup card).any (·.values.face.hasName name) do
      throw "unexpected casting player or exiled card"
    let some next := play? book progress.state (.castFromExile p (if accept then some [] else none))
      | throw "rejected transformed-cast choice"
    return next
  | .attackDefenders p assignments => do
    let mut attacks : List Attack := []
    for a in assignments do
      let some o := (controlled state p).find? (fun o => o.values.face.hasName a.creature &&
        !attacks.any (·.attacker == o.ref)) | throw s!"missing attacker {a.creature}"
      let defender ← match a.defender with
        | .player who => pure (.player who)
        | .card name => do pure (.object (← namedPermanent (state.board.inZone .battlefield) name fixture).ref)
      attacks := attacks ++ [⟨o.ref,defender⟩]
    declare book state p (.attackDefenders attacks) (.attack []) (attacks.length == 1)
  | .attackWithCosts p name confirmations => do
    let attacker ← namedPermanent (controlled state p) name fixture
    let attacks := [Attack.mk attacker.ref (.player p.opponent)]
    unless decide (AttackDeclarationOK state state.board p attacks) do throw "invalid attack before cost selection"
    let d := CombatDeclaration.attackers attacks
    let prepared := d.prepare state
    let b := prepared.position.board
    let mut remaining := prepared.charges
    for (answer, i) in confirmations.zipIdx do
      let charge? := match answer.source with
        | some who => remaining.find? fun c => (b.lookup c.source).any (·.values.face.hasName who)
        | none => if remaining.length == 1 then remaining.head? else none
      let some charge := charge? | throw "attack cost choice does not identify a pending charge"
      if !answer.pay then
        unless i+1 == confirmations.length do throw "unused choices after declining attack cost"
        let some next := play? book state (.act p (.attack [])) | throw "illegal empty declaration after declining"
        return next
      remaining := remaining.erase charge
    unless remaining.isEmpty do throw "missing attack cost confirmation"
    let some move := Play.prepareCombat? book state p d | throw "cannot fund the declared attack"
    let some next := play? book state move | throw "illegal paid attack"
    return next
  | .attackers p names => do
    let mut refs := []
    for name in names do
      let some o := (controlled state p).find? (fun o => o.values.face.name == name && !refs.contains o.ref)
        | throw s!"missing attacker {name}"
      refs := refs ++ [o.ref]
    declare book state p (.attack refs) (.attack []) (refs.length == 1)
  | .blockers p pairs => do
    let mut blocks := []
    for pair in pairs do
      let a ← namedPermanent ((controlled state p.opponent).filter (state.attackingCreatures.contains ·.ref)) pair.attacker fixture
      let eligible := (controlled state p).filter fun o => fixture ||
        (!blocks.contains ⟨o.ref,a.ref⟩ && o.values.face.blockCapacity.all
          (blocks.countP (fun (b : Block) => b.blocker == o.ref) < ·))
      let d ← namedPermanent eligible pair.blocker fixture
      blocks := blocks ++ [⟨d.ref, a.ref⟩]
    declare book state p (.block blocks) (.block []) (pairs.length == 1)
  | .advance dest combat _ => do
    let [next] ← arrive book state dest combat | throw "expected a single successor"
    return next

/-- Replay each exact step from the supplied snapshot. -/
def replayFrom [DecidableEq α] (book : Rulebook α) (start : State α) (commands : List Command) :
    Except String (State α) :=
  commands.zipIdx.foldlM (init := start) fun state (cmd, i) =>
    (runCommand book state false cmd).mapError (fun e => s!"instruction {i+1}: {e}")

private def withDefaults (defaults supplied : Json) : Except String Json := do
  for (key, _) in (← supplied.getObj?).toList do
    unless (defaults.getObjVal? key).isOk do throw s!"unknown snapshot field {key}"
  return defaults.mergeObj supplied

/-- Expanding printed names is a JSON convenience. A full Face may also be
supplied inline, so an arbitrary snapshot is independent of the catalogue. -/
def decodeState (j : Json) : Except String (State Text) := do
  let j ← match j.getObjVal? "graveyardChoice" with
    | .error _ => pure j
    | .ok legacy => do
      if (j.getObjVal? "resolutionPrompt").isOk then throw "snapshot contains two resolution prompts"
      let old : Option (GraveyardChoice Text) ← fromJson? legacy
      let prompt : Option (ResolutionPrompt Text) := old.map fun g =>
        ⟨g.owner, .graveyardOrder g.cards, g.origin, g.remaining⟩
      let fields := (← j.getObj?).toList.filter (·.1 != "graveyardChoice")
      pure (Json.mkObj (("resolutionPrompt", toJson prompt) :: fields))
  let cs ← (← j.getObjVal? "cards").getArr?
  let cs ← cs.mapM fun c => do
    let c ← upgradeAttachment (← upgradeCardKind c)
    let face ← match ← c.getObjVal? "printed" with
    | .str name =>
      let some face := catalog.find? (·.name == name) | throw s!"unknown card {name}"
      pure face
    | f =>
      let name ← f.getObjValAs? String "name"
      let types ← f.getObjValAs? (List CardType) "types"
      fromJson? (← withDefaults (toJson ({ name, types } : Face Text)) f)
    let owner ← c.getObjValAs? Player "owner"
    let place ← c.getObjValAs? Place "place"
    let defaults : Card Text := { printed := face, owner, place }
    withDefaults (toJson defaults) (c.setObjVal! "printed" (toJson face))
  -- The state decoder reconstructs these fields from a legacy combat position.
  -- Preserve omission until that decoder can inspect the actual attackers.
  let base := toJson ({cards := []} : State Text)
  let fields := (← base.getObj?).toList.filter fun (key,_) =>
    !["attackHistory","lastDefendingPlayers","skippedBlockers"].contains key || (j.getObjVal? key).isOk
  fromJson? (← withDefaults (Json.mkObj fields) (j.setObjVal! "cards" (.arr cs)))

/-- XMage EmblemOfCard takes the card's battlefield abilities and changes their
functioning zone to command. Its constructor also uses the card's name. -/
private def FixtureEmblem.add (s : State Text) (setup : FixtureEmblem) : Except String (State Text) := do
  let some face := catalog.find? (·.name == setup.card) | throw s!"unknown emblem source {setup.card}"
  let card : Card Text := {printed := face, owner := setup.player, place := .battlefield setup.player}
  let source := card.baseObject 0
  let abilities := face.abilities.filterMap fun a => match a with
    | .keyword _ | .tapForMana .. | .blockAllowance _ | .combatRestriction _ | .combatRequirement _ | .combatCost _ => some a
    | _ => (source.activeText? book a).bind fun
      | .spell _ => none
      | text => some (.text text)
  let first :: additional := abilities | throw "source has no modeled battlefield abilities"
  return s.giveEmblem setup.player {first, additional, name := some face.name}

def Script.check (t : Script) : Except String (List (State Text)) := do
  let book := replayBook
  let s ← decodeState t.start
  let s ← t.startingEmblems.foldlM FixtureEmblem.add s
  for check in t.initialChecks do
    unless check.holds book s do throw s!"pre-game observation failed: {repr check}"
  let start := if t.beginFirstTurn then
    let board := s.board
    let requests := (board.inZone .battlefield).flatMap (·.entryCounters book)
    let stamp := s.nextEffectTimestamp
    let setup := requests.foldl (fun st req => (req.apply book board st stamp).1) s
    enterUntap setup .one 1
    else s
  t.steps.zipIdx.foldlM (init := [start]) fun states (cmd, i) =>
    (do
      let branches ← states.mapM fun state => do
        if let .advance dest combat true := cmd then return ← arrive book state dest combat true
        if let .namedAnswer time p source answer := cmd then return ← namedSuccessors book state time p source answer
        if let .blockerAmounts time p blocker amounts := cmd then return ← blockerAmountSuccessors book state time p blocker amounts
        return [← runCommand book state t.beginFirstTurn cmd]
      return branches.flatten.eraseDups).mapError (fun e => s!"instruction {i+1}: {e}")

end Qedh.Tests.XMage
