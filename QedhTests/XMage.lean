import QedhTests.XMage.Snapshot

namespace Qedh.Tests.XMage
open Lean Cards

/-- XMage fixtures identify an activation by a prefix of its printed text.
Resolve the cue against the same generated ability data as the replay. -/
private def fixtureActivations : List (String × AbilityText) :=
  ([
    ("{1}, {T}, Sacrifice {this}: Copy target spell you control.", "Overloaded Mage-Ring", 0),
    ("{3}", "Hypnotic Grifter", 0),
    ("{1}: Prevent the next 1 damage that would be dealt to ", "Revered Elder", 0),
    ("{T}: You gain 1 life", "Soulmender", 0),
    ("{1}, {T}: End the turn", "Sundial of the Infinite", 0),
    ("{B}: Regenerate", "Drudge Skeletons", 0),
    ("{T}: Target unblocked attacking creature becomes blocked", "Trap Runner", 0),
    ("+1: Distribute", "Vivien, Arkbow Ranger", 0),
    ("+1: Until your next turn", "Jace, Architect of Thought", 0),
    ("{2}, {T}: Double", "The Skullspore Nexus", 0),
    ("{T}: Exchange", "Tree of Perdition", 1),
    ("Scavenge", "Deadbridge Goliath", 0),
    ("{T}, Sacrifice", "Fanatical Firebrand", 1),
    ("Tap an untapped red creature you control other than", "Impelled Giant", 1)
  ] : List (String × String × Nat)).filterMap fun (cue, name, index) => do
    let face ← Library.draftFace? name
    let ability ← face.abilities[index]?
    let text ← ability.text? Library.book
    return (cue, match text with | .scoped _ body => body | _ => text)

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

structure NamedZonePayment where
  component : Nat
  zone : ZoneKind
  name : String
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
  | tapForMana (actor : Player) (unit : Mana)
  | crew (actor : Player) (power : Nat) (tappedForCost : List String)
  | activateTapDamage (actor : Player) (amount : Nat) (target : Player)
  | equip (actor : Player) (generic : Nat) (target : String)
  | activateForManaCost (actor : Player) (generic : Nat) (exact : List Mana)
  | activateLifeDraw (actor : Player) (life : Nat)
  | playLand (actor : Player) (card : String)
  | cast (actor : Player) (card : String) (target : Option NamedTarget) (x := 0) (modes : ModeChoices := []) (furtherTargets : List NamedTarget := []) (targetCounts : List Nat := []) (divisions : List TargetDivision := [])
      (zonePayments : List NamedZonePayment := []) (alternative : Option StackCastKind := none)
      (splices : List String := [])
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
      let fields := if (fields.getObjVal? "zonePayments").isOk then fields else fields.setObjVal! "zonePayments" (.arr #[])
      let fields := if (fields.getObjVal? "x").isOk then fields else fields.setObjVal! "x" (toJson 0)
      let fields := if (fields.getObjVal? "modes").isOk then fields else fields.setObjVal! "modes" (.arr #[])
      let fields := if (fields.getObjVal? "furtherTargets").isOk then fields else fields.setObjVal! "furtherTargets" (.arr #[])
      let fields := if (fields.getObjVal? "targetCounts").isOk then fields else fields.setObjVal! "targetCounts" (.arr #[])
      let fields := if (fields.getObjVal? "divisions").isOk then fields else fields.setObjVal! "divisions" (.arr #[])
      let fields := if (fields.getObjVal? "alternative").isOk then fields else fields.setObjVal! "alternative" .null
      let fields := if (fields.getObjVal? "splices").isOk then fields else fields.setObjVal! "splices" (.arr #[])
      return ← decodeMoveSpec (j.setObjVal! "cast" fields)
    decodeMoveSpec j

structure CombatConfirmation where
  source : Option String
  pay : Bool
  deriving FromJson, DecidableEq, Repr

inductive Command where
  | play (move : MoveSpec) (inferUniqueTarget := false)
  | expectLegal (move : MoveSpec) (expected : Bool)
  | expect (observation : Expectation)
  | battle (controller protector : Player) (name : String)
  | castOffered (time : Play.Moment) (actor : Player) (card : String) (zone : ZoneKind) (face : CastFace) (accept : Bool)
  | attackDefenders (actor : Player) (attacks : List NamedAttack)
  | attackers (actor : Player) (names : List String)
  | attackWithCosts (actor : Player) (name : String) (confirmations : List CombatConfirmation) (defender : Option NamedTarget := none)
  | blockers (actor : Player) (pairs : List NamedBlock)
  | blockerAmounts (time : Play.Moment) (actor : Player) (blocker : String) (amounts : List Nat)
  | checkEquip (actor : Player) (generic : Nat) (expected : Bool)
  | checkAbilityCopy (actor : Player) (generic : Nat) (expected : Bool)
  | checkCast (actor : Player) (name : String) (expected : Bool) (alternative : Option StackCastKind := none)
  | manaPoolCount (actor : Player) (units : List Mana) (count : Nat)
  | permanentCounterCount (actor : Player) (name : String) (kind : CounterKind) (count : Nat)
  | singleManaAvailable (actor : Player) (color : Color)
  | spellOnStack (name : String)
  | triggerOnStack (source : String)
  | chooseCopyTarget (time : Play.Moment) (actor : Player) (source : String) (target : NamedTarget)
  | formAnswer (time : Play.Moment) (actor : Player) (source : String) (stats : Stats)
      (types : List CardType) (subtype : Option String) (keyword : Option Keyword)
  | triggerModes (time : Play.Moment) (actor : Player) (source : String) (indices : List Nat)
  | triggerPlayer (time : Play.Moment) (actor : Player) (source : Option String) (target : Player)
  | triggerTargets (time : Play.Moment) (actor : Player) (source : String) (targets : List NamedTarget)
  | librarySplitAnswer (time : Play.Moment) (actor : Player) (source : String) (action : LibrarySplitAction)
      (aside : List String) (firstPlaced : Option String)
  | answerDivision (deadline : Play.Moment) (actor : Player) (shares : List (NamedTarget × Nat))
  | namedAnswer (time : Play.Moment) (actor : Player) (source answer : String)
  | manaAnswer (time : Play.Moment) (actor : Player) (source : String) (answer : Bool)
  | confirmAnswer (time : Play.Moment) (actor : Player) (source : String) (answer : Bool)
  | startingLoreAnswer (time : Play.Moment) (actor : Player) (saga : String) (amount : Nat)
  | resolveOnce (time : Play.Moment) (source : String)
  | inspectPermanent (actor : Option Player) (name : String) (check : PermanentCheck)
  | zoneChangeCount (zone : Zone) (name : String) (permanentCount : Option Nat) (cardCount : Nat)
  | tapped (card : String) (value : Bool)
  | tappedCount (name : String) (tapped : Bool) (count : Nat)
  | advance (destination : Play.Destination) (combat : Play.CombatPolicy) (unrecordedChoices : Bool := false)
  deriving FromJson, DecidableEq, Repr

abbrev Command.castDefeated (time : Play.Moment) (actor : Player) (battle : String) (accept : Bool) : Command :=
  .castOffered time actor battle .exile .transformed accept

private def decodeCommand (j : Json) : Except String Command := fromJson? j
attribute [-instance] instFromJsonCommand
instance : FromJson Command where
  fromJson? j := do
    if let .ok fields := j.getObjVal? "castDefeated" then
      return .castDefeated (← fields.getObjValAs? _ "time") (← fields.getObjValAs? _ "actor")
        (← fields.getObjValAs? _ "battle") (← fields.getObjValAs? _ "accept")
    if let .ok fields := j.getObjVal? "play" then
      if !(fields.getObjVal? "inferUniqueTarget").isOk then
        return ← decodeCommand (j.setObjVal! "play" (fields.setObjVal! "inferUniqueTarget" (.bool false)))
    if let .ok fields := j.getObjVal? "checkCast" then
      if !(fields.getObjVal? "alternative").isOk then
        return ← decodeCommand (j.setObjVal! "checkCast" (fields.setObjVal! "alternative" .null))
    decodeCommand j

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
  shuffledWindow : Option (Player × Nat) := none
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

private def CastMethod.matchesKind (kind : StackCastKind) : CastMethod → Bool
  | .usingAlternative _ option _ => option.kind == kind
  | _ => false

private def hasCast [DecidableEq α] (book : Rulebook α) (v : Situation α) (card : Object α)
    (kind : Option StackCastKind) : Bool := Id.run do
  let methods := (v.castMethods book (some card)).filter fun method =>
    kind.all (fun requested => CastMethod.matchesKind requested method)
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

private def alternativeMoves [DecidableEq α] (book : Rulebook α) (s : State α) (seed : Nat) : Play.Decision → List Move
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
  | .selectHolders p offer => Id.run do
    let some prompt := s.resolutionPrompt | return []
    let .instructionChoice (.holders _ body) := prompt.question | return []
    let .finishProliferate _ _ := body.op | return []
    -- A non-strict TestPlayer delegates this beneficial, optional subset
    -- to ComputerPlayer, which selects every eligible item on its side.
    let board := s.board
    let chosen := offer.options.filter fun
      | .player who => who == p
      | .object r => (board.lookup r).any (·.values.controller == some p)
    return [.selectHolders p chosen]
  -- The non-strict upstream TestPlayer delegates an unscripted replacement
  -- to ComputerPlayer.chooseReplacementEffect, which selects index zero.
  | .chooseDrawReplacement p options => options.head?.toList.map (.chooseDrawReplacement p)
  | .discard p => Id.run do
    let board := s.board
    let hand := board.handCards p
    let some first := hand.head? | return []
    -- A fixture containing only copies of one face specifies no distinct
    -- card name for the upstream computer to prefer when discarding.
    if !hand.all (fun o => o.values.face == first.values.face) then return []
    let count := board.excessHandCards book p (s.baseMaximumHandSize p)
    return [.act p (.discard ((hand.take count).map Object.ref))]
  | .chooseTokenReplacement p options => options.map (.chooseTokenReplacement p ·)
  | .chooseCopyTargets p _ targets => Id.run do
    let [.player victim] := targets | return []
    let some prompt := s.resolutionPrompt | return []
    let .copyTargets _ _ (some batch) := prompt.question | return []
    let [body] := batch.source.face.spellBodies book batch.source.spell.card.chosenModes | return []
    let [.damageTarget _ _] := body.instructions | return []
    -- The pinned XMage AI selects a good target before a bad target. For
    -- a damage spell, reuse the opposing player only when there is no
    -- other legal opposing object to damage.
    -- Mage.Server.Plugins/Mage.Player.AI/src/mage/player/ai/ComputerPlayer.java, makeChoice
    if victim != p.opponent || (s.board.inZone .battlefield).any (fun o =>
        o.values.controller == some victim && batch.source.allowsTargets book s p [.object o.ref]) then
      return []
    return [.chooseCopyTargets p targets]
  | .orderGraveyard p [a,b] => [.orderGraveyard p [a,b], .orderGraveyard p [b,a]]
  | .damage _ => damageChoices s
  | .triggers p =>
    let mine := s.triggersToPlace.filter (·.controller == p)
    if mine.all (fun a => match a.program with | .fixed body => body.targetSlots.isEmpty | _ => false) then
      (orders (mine.map AbilityInstance.id)).flatMap fun ids =>
        let choices := ids.map fun id => match (mine.find? (·.id == id)).bind (·.delayed) with
          | some d => if d.alternatives.isEmpty then [TriggerChoice.plain id] else
              (List.range (d.alternatives.length + 1)).map fun i => {id, occurrence := some i}
          | none => [.plain id]
        (choices.foldr (fun options rest => options.flatMap fun c => rest.map (c :: ·)) [[]]).map (.stackTriggers p)
    else []
  | .stateBased batch => Id.run do
    let mut shields : List (List (Ref × ResolutionSubject)) := [[]]
    let mut keepers : List (List Ref) := [[]]
    for a in batch do
      if let .regenerate r _ options := a then
        shields := shields.flatMap fun prev => options.map (fun creator => (r,creator) :: prev)
      if let .legend _ _ members := a then
        keepers := keepers.flatMap fun prev => members.map (fun r => prev ++ [r])
    -- For each choice, enumerate same-owner graveyard orderings as well.
    let deaths := batch.filterMap fun | .die r _ => some r | _ => none
    let groups := batch.filterMap fun | .legend _ _ members => some members | _ => none
    return keepers.flatMap fun keep =>
      let removed := (groups.zip keep).flatMap fun (members,chosen) => members.erase chosen
      let slots := ((deaths ++ removed).map Ref.slot).eraseDups
      let mine := fun p => slots.filter (fun i => s.cards[i]?.any fun c =>
        c.owner == p && s.board.graveyardDestination ⟨i,c.generation⟩ == .graveyard)
      (orders (mine .one)).flatMap fun as => (orders (mine .two)).flatMap fun bs =>
        shields.map fun selected => .stateBased (as ++ bs) keep selected
  | _ => []

private def arrivals [DecidableEq α] (book : Rulebook α) (s : State α) (dest : Play.Destination)
    (combat : Play.CombatPolicy) (explore fixtureOrders : Bool) (budget : Nat) : Except String (List (State α)) := do
  let r := Play.advance book s dest combat budget
  match r.reason, dest with
  | .reached, _ | .gameOver _, .quiet _ => return [r.state]
  | .needsChoice d, _ =>
    -- A pair entering the graveyard has exactly two orders. A fixture can
    -- omit this order when its assertions hold under both continuations.
    let isPair := match d with | .orderGraveyard _ [_,_] => true | _ => false
    unless explore || (fixtureOrders && isPair) do throw s!"at {repr (Play.Moment.now r.state)}: {repr r.reason}"
    let successors := ((alternativeMoves book r.state budget d).filterMap (play? book r.state)).eraseDups
    if successors.isEmpty then throw s!"unhandled decision {repr d}"
    match budget with
    | 0 => throw "replay move limit"
    | n+1 =>
      return (← successors.mapM fun st => arrivals book st dest combat explore fixtureOrders (n - r.moves.length)).flatten
  | why, _ => throw s!"at {repr (Play.Moment.now r.state)}, advancing to {repr dest}: {repr why}"
termination_by budget
decreasing_by omega

private def arrive [DecidableEq α] (book : Rulebook α) (s : State α) (dest : Play.Destination)
    (combat : Play.CombatPolicy) (explore := false) (fixtureOrders := false) := Id.run do
  let target := match dest with
    | .atStep t | .afterStep t | .priority t _ | .quiet t => t
  let budget := 64 * (1 + (target.turn - s.turn)) + 4 * (s.cards.length + s.stack.length)
  return arrivals book s dest combat explore fixtureOrders budget

/-- A permissive XMage fixture may omit a mandatory target. Fill it only
when the live position and the declared slot determine a unique answer. -/
private def fillUniqueTarget (ctx : TargetContext α) (self : StackId) (enabled : Bool)
    (slots : List TargetSlot) (named : List Target) : List Target := Id.run do
  unless enabled && named.isEmpty do return named
  let [slot] := slots | return named
  if slot.groupRange?.isSome then return named
  let [target] := ctx.candidates.filter (slot.accepts ctx self) | return named
  return [target]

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
private def namedActionTargets (s : State α) (p : Player) (self : StackId) (slots : List TargetSlot)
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
            decl.memberSlot.accepts ctx self (.object o.ref)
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

/-- For an expected rejection, check the casting announcement independently
of the payment planner. CR 734.1 rules out every payment for an illegal action. -/
private def MoveSpec.successor? [DecidableEq α] (book : Rulebook α) (s : State α) (spec : MoveSpec)
    (fixture : Bool := false) (verifyCastRejection : Bool := false) (inferUniqueTarget := false) :
    Except String (Option (State α)) := do
  let fromHand := fun p name =>
    let hand := s.board.inZone (.hand p)
    if fixture then match hand.find? (fun (o : Object α) => o.values.face.name == name) with
      | some o => .ok o
      | none => .error s!"no {name} in hand"
    else lookupCard hand name
  let move ← match spec with
    | .exact m => pure (some m)
    | .crew p power payments => do
      let field := (s.board.inZone .battlefield).filter (·.values.controller == some p)
      let tappedForCost ← payments.mapM fun name => do return (← lookupCard field name).ref
      let candidates := field.flatMap fun o => o.values.face.abilities.zipIdx.filterMap fun (a,i) => do
        guard (a == .crew power)
        Play.prepareActivation? book s p o.ref i [] {tappedForCost}
      match candidates with
      | [] => pure none
      | [m] => pure (some m)
      | _ => throw "ambiguous crew activation"
    | .activateText p cue names divisions payments => do
      let matchingText := fixtureActivations.filter fun (text,_) => text.startsWith cue
      if matchingText.isEmpty then throw s!"unknown ability text: {cue}"
      let controlled := (s.board.inZone .battlefield).filter fun o => o.values.controller == some p
      let tappedForCost ← payments.mapM fun name => do return (← lookupCard controlled name).ref
      let sources := s.board.flatMap fun o => o.values.face.abilities.zipIdx.filterMap fun (a,i) => do
        let definition ← o.activeText? book a
        guard (o.controllerOrOwner == p && matchingText.any (·.2 == definition))
        let .activated _ body _ := definition | none
        return (o.ref,i,body.targetSlots)
      let self := StackId.ability s.nextAbilityId
      let candidates ← sources.filterMapM fun (source,i,slots) => do
        let targets ← namedActionTargets s p self slots names []
        let actual := fillUniqueTarget {s.targetContext with proposedController := some p} self inferUniqueTarget slots targets
        return Play.prepareActivation? book s p source i actual {divisions,tappedForCost}
      match candidates with
      | [] => pure none
      | [m] => pure (some m)
      | _ => throw s!"ambiguous activation: {cue}"
    | .tapForMana p unit => do
      let candidates := (s.board.inZone .battlefield).filter fun o =>
        o.values.face.abilities.contains (.tapForMana unit []) && isLegal book s p (.tapForMana o.ref unit)
      match candidates with
      | [] => pure none
      | [o] => pure (some (.act p (.tapForMana o.ref unit)))
      | first :: rest =>
        if fixture && s.effects.isEmpty && first.values.face.supertypes == [.basic] &&
            first.values.face.types == [.land] && rest.all (fun o => o.values == first.values && o.card == first.card) then
          pure (some (.act p (.tapForMana first.ref unit)))
        else throw s!"ambiguous source for a tap ability producing {repr unit}"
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
    | .activateForManaCost p generic units => do
      let candidates := s.board.flatMap fun o => o.values.face.abilities.zipIdx.filterMap fun (a, i) => do
        guard (o.controllerOrOwner == p)
        let .activated cost body _ ← o.activeText? book a | none
        guard (cost == {mana := {generic, exact := units}} && body.targetSlots.isEmpty)
        Play.prepareActivation? book s p o.ref i []
      match candidates with
      | [] => pure none
      | [m] => pure (some m)
      | _ => throw "ambiguous activation with the specified mana cost"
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
    | .cast p name target x modes furtherTargets targetCounts divisions payments alternative donors => do
      let card ← fromHand p name
      let situation : Situation α := ⟨s,s.board,p⟩
      let splices : List SpliceChoice ← donors.foldlM (init := []) fun chosen name => do
        let available := (s.board.inZone (.hand p)).filter fun o =>
          o.ref != card.ref && !(chosen.any (·.card == o.ref))
        let some donor := available.find? (·.values.face.name == name) | throw s!"no {name} to splice"
        let splice := donor.values.face.abilities.zipIdx.filterMap fun (ability,index) => do
          let .splice .. ← donor.activeText? book ability | none
          return index
        let [ability] := splice | throw s!"expected one splice ability on {name}"
        return chosen ++ [{card := donor.ref,ability}]
      let zonePayments ← payments.foldlM (init := []) fun (chosen : List (Nat × Ref)) payment => do
        let candidates := s.board.filter fun o => o.zone.kind == payment.zone && o.controllerOrOwner == p &&
          !(chosen.any (·.2 == o.ref))
        let paid ← if !fixture then lookupCard candidates payment.name else
          match candidates.find? (·.values.face.name == payment.name) with
          | some candidate => pure candidate
          | none => throw s!"no matching payment card named {payment.name}"
        return chosen ++ [(payment.component,paid.ref)]
      let choices : AnnouncementChoices := {x, targetCounts, divisions, zonePayments, splices}
      let bodies ← if splices.isEmpty then pure (card.values.face.spellBodies book modes) else do
        let some proposed := (situation.announceCast? book card [] (choices := choices) (modes := modes)).bind
          (·.proposedSpell? card.ref) | throw s!"could not inspect the spliced cast of {name}"
        let some selected := proposed.spell.selectedSpell? book | throw s!"invalid modes for {name}"
        pure selected.bodies
      let slots := bodies.flatMap AbilityBody.targetSlots
      let targets ← namedActionTargets s p (.spell card.ref) slots (target.toList ++ furtherTargets) targetCounts
      let targets := fillUniqueTarget {s.targetContext with proposedController := some p} (.spell card.ref)
        inferUniqueTarget slots targets
      let methods := alternative.elim [.ordinary] fun kind =>
        (situation.castMethods book (some card)).filter (CastMethod.matchesKind kind ·)
      if verifyCastRejection then
        for method in methods do
          let some announced := situation.announceCast? book card targets (.byAction method) choices modes
            | continue
          let some proposed := announced.proposedSpell? card.ref | throw s!"could not inspect the proposed cast of {name}"
          let alternatives := (method.price.symbolChoices proposed.spell.values.face.cost choices.toCostChoices).flatMap
            proposed.spell.spliceSymbolChoices
          if alternatives.isEmpty then throw s!"cannot validate rejection of {name} with unsupported cost symbols"
          for payment in alternatives do
            let action := Action.cast card.ref targets method {choices with toCostChoices := payment} modes
            if isLegal book s p action then throw s!"expected a rejected cast of {name}, found a legal announcement"
        return none
      pure (methods.findSome? fun method => Play.prepareCast? book s p card.ref targets method choices modes)
  return move.bind (play? book s)

private def controlled (s : State α) (p : Player) :=
  (s.board.inZone .battlefield).filter (·.values.controller == some p)

private def fixturePermanentIndex? (name : String) : Option (String × Nat) :=
  match name.splitOn ":" with
  | [base, suffix] => suffix.toNat?.map (base, ·)
  | _ => none

/-- XMage TestPlayer.findPermanent selects the earliest matching battlefield
entry for an unindexed name. Initial fixture ties retain insertion order. -/
private def namedPermanent (cards : Board α) (name : String) (fixture : Bool) : Except String (Object α) := do
  if !fixture then return ← lookupCard cards name
  let (printed, index) := (fixturePermanentIndex? name).getD (name, 0)
  let eligible := cards.filter (·.values.face.name == printed)
  let some first := (orderedBy (fun a b => a.card.position ≥ b.card.position) eligible)[index]?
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
    (stopBefore := fun | .selectObject owner _ => owner == p | _ => false)
  let s := progress.state
  let .needsChoice decision := progress.reason | throw "expected a pending choice"
  let fromSpell := s.resolutionPrompt.any fun prompt => match prompt.origin with
    | .spell spell => spell.values.face.hasName source | _ => false
  let fromSource := s.resolutionPrompt.any fun prompt =>
    (prompt.origin.currentOrLastSource? s).any (·.values.face.hasName source)
  let named := fun r => (s.board.lookup r).any (·.values.face.hasName answer)
  let moves ← match decision with
    | .selectObject owner options => do
      unless owner == p && fromSource do throw "unexpected object chooser or resolving source"
      pure ((options.filter named).map (Move.selectObject p))
    | .chooseCardName owner _ => do
      unless owner == p && fromSpell do throw "unexpected chooser or resolving spell"
      pure [Move.chooseCardName p answer]
    | .chooseColor owner options => do
      unless owner == p && fromSource && Play.Moment.now s == time do throw "unexpected color chooser or resolving source"
      let choice ← match answer.toLower with
        | "white" => pure (.color .white) | "blue" => pure (.color .blue)
        | "black" => pure (.color .black) | "red" => pure (.color .red)
        | "green" => pure (.color .green) | "artifacts" => pure .artifacts
        | _ => throw s!"unknown color choice: {answer}"
      unless options.contains choice do throw s!"unoffered color choice: {answer}"
      pure [Move.chooseColor p choice]
    | .chooseDrawReplacement owner options => do
      unless owner == p && fromSpell do throw "unexpected chooser or draw instruction"
      pure ((options.filter (fun id => named id.source)).map (Move.chooseDrawReplacement p))
    | .chooseDamageSource owner options => do
      unless owner == p && fromSpell && Play.Moment.now s == time do throw "unexpected chooser or damage-source instruction"
      let namesSource := fun r => named r || s.stack.any (fun item =>
        item.sourceRef == r && (item.currentOrLastSource? s).any (·.values.face.hasName answer))
      pure ((options.filter (fun | .object r => namesSource r | .ability _ => false)).map (Move.chooseDamageSource p))
    | .chooseTokenReplacement owner options => do
      unless owner == p && fromSpell do throw "unexpected chooser or token instruction"
      pure ((options.filter (fun id => named id.source)).map (Move.chooseTokenReplacement p))
    | .stateBased [.regenerate r owner options] => do
      unless owner == p do throw "unexpected regeneration chooser"
      pure ((options.filter (fun creator => named creator.source)).map (fun creator => Move.stateBased [] [] [(r,creator)]))
    | .chooseDestructionReplacement owner _ options => do
      unless owner == p && fromSpell do throw "unexpected destruction replacement chooser or spell"
      pure ((options.filter (fun | .regenerate creator => named creator.source | .shieldCounter => false)).map
        (Move.chooseDestructionReplacement p))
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
    (p : Player) (source : Option String) (targets : List NamedTarget) (modes : Option (List Nat)) : Except String (State α) := do
  let progress := Play.advance book state (.quiet time) .decline
  let s := progress.state
  let .needsChoice (.triggers chooser) := progress.reason | throw "expected a trigger announcement"
  let [a] := s.triggersToPlace.filter (·.controller == p) | throw "ambiguous trigger queue"
  unless chooser == p && source.all (fun name => (s.board.lookup a.source <|> a.lastKnownSource).any (·.values.face.hasName name)) do
    throw "unexpected controller or source for trigger announcement"
  let chosen ← targets.mapM fun
    | .player who => pure (.player who)
    | .card name => do return .object (← lookupCard s.board name).ref
  let some next := play? book s (.stackTriggers p [.mk a.id chosen modes]) | throw "illegal trigger announcement"
  return next

private def runCommand [DecidableEq α] (book : Rulebook α) (state : State α) (fixture : Bool) :
    Command → Except String (State α)
  | .play m infer => do
    let some next ← m.successor? book state fixture (inferUniqueTarget := fixture && infer) | throw s!"illegal move at {repr (Play.Moment.now state)}: {repr m}"
    return next
  | .expectLegal m expected => do
    let legal := (← m.successor? book state (verifyCastRejection := !expected)).isSome
    unless legal == expected do throw s!"expected legality {expected}, observed {legal} for {repr m}"
    return state
  | .expect e => do
    unless e.holds book state do throw s!"false observation: {repr e}"
    return state
  | .checkCast p name expected kind => do
    let cards := state.board.filter (·.values.face.name == name)
    let legal := cards.any fun card => hasCast book ⟨state, state.board, p⟩ card kind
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
  | .manaPoolCount p units expected => do
    for unit in units do
      let actual := (state.mana p).count unit
      unless actual == expected do
        throw s!"expected {expected} units of {repr unit} in {repr p}'s pool, found {actual}"
    return state
  | .permanentCounterCount p name kind expected => do
    -- XMage starts at zero and overwrites the count for each matching permanent.
    -- Distinct counts would require the upstream battlefield iteration order.
    let permanents := (controlled state p).filter (·.values.face.hasName name)
    let counts := (permanents.map (·.card.counters.count kind)).eraseDups
    let actual ← match counts with
      | [] => pure 0
      | [n] => pure n
      | _ => throw s!"ambiguous counter counts on {name} controlled by {repr p}"
    unless actual == expected do
      throw s!"expected {expected} {repr kind} counters on {name}, found {actual}"
    return state
  | .singleManaAvailable p color => do
    let b := state.board
    let available := (fundingPermanents ⟨state,b,p⟩ book).map fun (r, choices) =>
      (choices.map (fun m => (resolveManaTap book state p r m).units)).eraseDups
    let unit := Mana.colored color
    unless (state.mana p == [unit] && available.isEmpty) ||
        (state.mana p == [] && available == [[[unit]]]) do throw "unexpected available mana"
    return state
  | .spellOnStack name => do
    unless (state.board.inZone .stack).any (·.values.face.name == name) do throw s!"missing stack spell {name}"
    return state
  | .triggerOnStack source => do
    let present := state.stackAbilities.any fun entry => match entry.ability.origin with
      | .trigger .. => (state.board.lookup entry.ability.source <|> entry.ability.lastKnownSource).any
          (·.values.face.hasName source)
      | _ => false
    unless present do throw s!"missing stack trigger from {source}"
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
  | .triggerTargets time p source targets => announceTrigger book state time p source targets none
  | .librarySplitAnswer time p source action aside firstPlaced => do
    let progress := Play.advance book state (.quiet time) .decline
    let s := progress.state
    let .needsChoice (.resolution (some owner) (.librarySplit actual refs)) := progress.reason |
      throw "expected a library partition"
    let some (prompt,_,_) := s.librarySplitBatch? | throw "missing private library inspection"
    let .spell spell := prompt.origin | throw "expected the resolving library spell"
    unless actual == action && owner == p && spell.values.face.name == source do
      throw "library choice belongs to a different action, spell or player"
    let names ← refs.mapM fun r => do
      let some obj := s.board.lookup r | throw "inspected card has left the library"
      return obj.values.face.name
    unless names.length ≤ 2 && names.Nodup && aside.Nodup && aside.all names.contains do
      throw "ambiguous or ineligible named cards in two-card partition"
    let top := names.filter (!aside.contains ·)
    let (top,rest) ← match top,aside,firstPlaced with
      | [a,b],[],some first => do
        unless first == a || first == b do throw "unexpected card in top ordering"
        pure (if first == a then [b,a] else [a,b],[])
      | [],[a,b],some first => do
        unless first == a || first == b do throw "unexpected card in the second group"
        pure ([],if first == a then [a,b] else [b,a])
      | [],_,none => do
        unless action == .surveil || aside.length ≤ 1 do throw "missing bottom order choice"
        pure ([],aside)
      | _,_,none => do
        unless top.length ≤ 1 && aside.length ≤ 1 do throw "missing library order choice"
        pure (top,aside)
      | _,_,_ => throw "unused library order choice"
    let byName := names.zip refs
    let choice := LibrarySplit.mk (top.filterMap (byName.lookup ·)) (rest.filterMap (byName.lookup ·))
    let some after := play? book s (.splitLibrary p choice) | throw "illegal library partition"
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
  | .manaAnswer time p source answer => do
    let progress := Play.advance book state (.quiet time) .decline
      (stopBefore := fun | .payMana .. => true | _ => false)
    let s := progress.state
    let .needsChoice (.payMana owner cost) := progress.reason | throw "expected an optional mana payment"
    unless Play.Moment.now s == time && owner == p && s.resolutionPrompt.any (fun prompt =>
      (prompt.origin.currentOrLastSource? s).any (·.values.face.hasName source)) do
      throw "unexpected time, payer or source for optional mana payment"
    let payment ← if answer then do
        let some payment := Play.preparePayment? book s p cost | throw "cannot pay the requested mana"
        pure (some payment)
      else pure none
    let some next := play? book s (.answerManaPayment p payment) | throw "illegal mana payment answer"
    return next
  | .confirmAnswer time p source answer => do
    let progress := Play.advance book state (.quiet time) .decline
      (stopBefore := fun | .confirm .. => true | _ => false)
    let s := progress.state
    let .needsChoice (.confirm owner options) := progress.reason | throw "expected a yes/no choice"
    unless owner == p && options.contains answer && s.resolutionPrompt.any (fun prompt =>
      (prompt.origin.currentOrLastSource? s).any (·.values.face.hasName source)) do
      throw "unexpected yes/no chooser, source or answer"
    let some next := play? book s (.confirm p answer) | throw "illegal yes/no answer"
    return next
  | .startingLoreAnswer time p saga amount => do
    let progress := Play.advance book state (.quiet time) .decline
      (stopBefore := fun | .resolution _ (.chooseNumber _) => true | _ => false)
    let s := progress.state
    let some prompt := s.resolutionPrompt | throw "expected a starting lore choice"
    let .entryNumber _ (.card card ..) := prompt.question | throw "expected a Saga entering the battlefield"
    unless Play.Moment.now s == time && prompt.owner == p &&
        (s.board.lookup card).any (·.values.face.hasName saga) do
      throw "unexpected time, chooser or Saga for the starting lore choice"
    let some next := play? book s (.chooseNumber p amount) | throw "illegal starting lore answer"
    return next
  | .resolveOnce time source => do
    let first :: rest := state.stack | throw "expected a stack object before the resolution wait"
    unless Play.Moment.now state == time && (first.currentOrLastSource? state).any (·.values.face.hasName source) do
      throw "the resolution wait does not match the scheduled source"
    let progress := Play.advance book state (.quiet time) .decline (maxMoves := if state.passed then 1 else 2)
    unless Play.Moment.now progress.state == time && progress.state.stack.map (·.id) == rest.map (·.id) do
      throw "the resolution wait must remove exactly one stack object"
    return progress.state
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
  | .castOffered time p name zone face accept => do
    let progress := Play.advance book state (.afterStep time) .decline
    let .needsChoice (.castOfferedCard chooser card actualZone actualFace .withoutManaCost _ _ _) := progress.reason
      | throw "expected an offer to cast without paying the mana cost"
    unless Play.Moment.now progress.state == time && chooser == p && actualZone.kind == zone && actualFace == face &&
      (progress.state.board.lookup card).any (·.values.face.hasName name) do
      throw "unexpected time, player, origin, face or card in casting offer"
    let some next := play? book progress.state (.castOfferedCard p (if accept then some [] else none))
      | throw "rejected casting choice"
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
  | .attackWithCosts p name confirmations defender => do
    let attacker ← namedPermanent (controlled state p) name fixture
    let target ← match defender with
      | none => pure (.player p.opponent)
      | some (.player who) => pure (.player who)
      | some (.card n) => do pure (.object (← namedPermanent (state.board.inZone .battlefield) n fixture).ref)
    let attacks := [Attack.mk attacker.ref target]
    unless decide (AttackDeclarationOK state state.board p attacks) do throw "invalid attack before cost selection"
    let d := CombatDeclaration.attackers attacks
    let prepared := d.prepare state
    let b := prepared.position.board
    let mut remaining := prepared.charges.zipIdx
    let mut queue := confirmations
    let mut choices : List CombatCostChoice := []
    for _ in prepared.charges do
      let answer :: rest := queue | throw "missing attack cost confirmation"
      queue := rest
      let selected := match answer.source with
        | some who => remaining.find? fun (entry : CombatCharge × Nat) => (b.lookup entry.1.source).any (fun (o : Object α) => o.values.face.hasName who)
        | none => if remaining.length == 1 then remaining.head? else none
      let some (charge,i) := selected | throw "attack cost choice does not identify a pending charge"
      if !answer.pay then
        unless queue.isEmpty do throw "unused choices after declining attack cost"
        let some next := play? book state (.act p (.attack [])) | throw "illegal empty declaration after declining"
        return next
      remaining := remaining.erase (charge,i)
      let mut symbols : List SymbolPayment := []
      for symbol in charge.price.mana.symbols do
        match symbol with
        | .phyrexian color =>
          let choice :: more := queue | throw "missing Phyrexian payment choice"
          unless choice.source.isNone do throw "expected a mana-or-life choice"
          symbols := symbols ++ [if choice.pay then SymbolPayment.life else SymbolPayment.mana (.unit (.colored color))]
          queue := more
        | _ => unless (symbol.paymentOptions 0).length == 1 do throw "unsupported combat symbol choice"
      choices := choices ++ [({charge := i, symbols} : CombatCostChoice)]
    unless queue.isEmpty do throw "unused attack cost choices"
    let some move := Play.prepareCombat? book state p d choices | throw "cannot fund the declared attack"
    let some next := play? book state move | throw "illegal paid attack"
    return next
  | .attackers p names => do
    let mut refs := []
    for name in names do
      let cards := controlled state p
      let o ← if fixture && (fixturePermanentIndex? name).isSome then
        namedPermanent cards name true
      else do
        let some o := cards.find? (fun o => o.values.face.name == name && !refs.contains o.ref)
          | throw s!"missing attacker {name}"
        pure o
      if refs.contains o.ref then throw s!"repeated attacker {name}"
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
    if fixture && !(isLegal book state p (.block blocks)) then
      -- XMage schedules block attempts separately. Drop individually illegal
      -- attempts and check the remaining declaration as a group.
      let board := state.board
      blocks := blocks.filter (canBlock state board)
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
    let owner ← c.getObjValAs? Player "owner"
    let place ← c.getObjValAs? Place "place"
    let defaults : Card Text ← match ← c.getObjVal? "printed" with
    | .str name => do
      let some face := Library.draftFace? name | throw s!"unknown card {name}"
      if let some pair := Library.book.oracleCardFaces.find? (fun pair =>
          pair.layout == .transformingDoubleFaced && pair.alternative.name == name) then
        let showing := match place with | .battlefield .. | .stack .. => some face | _ => none
        pure ({printed := pair.front, backFaceUp := showing, owner, place} : Card Text)
      else pure ({printed := face, owner, place} : Card Text)
    | f => do
      let name ← f.getObjValAs? String "name"
      let types ← f.getObjValAs? (List CardType) "types"
      let face ← fromJson? (← withDefaults (toJson ({ name, types } : Face Text)) f)
      pure ({printed := face, owner, place} : Card Text)
    withDefaults (toJson defaults) (c.setObjVal! "printed" (toJson defaults.printed))
  -- The state decoder reconstructs these fields from a legacy combat position.
  -- Preserve omission until that decoder can inspect the actual attackers.
  let base := toJson ({cards := []} : State Text)
  let fields := (← base.getObj?).toList.filter fun (key,_) =>
    !["attackHistory","lastDefendingPlayers","skippedBlockers"].contains key || (j.getObjVal? key).isOk
  fromJson? (← withDefaults (Json.mkObj fields) (j.setObjVal! "cards" (.arr cs)))

/-- XMage EmblemOfCard takes the card's battlefield abilities and changes their
functioning zone to command. Its constructor also uses the card's name. -/
private def FixtureEmblem.add (s : State Text) (setup : FixtureEmblem) : Except String (State Text) := do
  let some face := Library.draftFace? setup.card | throw s!"unknown emblem source {setup.card}"
  let card : Card Text := {printed := face, owner := setup.player, place := .battlefield setup.player}
  let source := card.baseObject 0
  let abilities := face.abilities.filterMap fun a => match a with
    | .keyword _ | .tapForMana .. | .blockAllowance _ | .combatRestriction _ | .combatRequirement _ | .combatCost _ => some a
    | _ => (source.activeText? book a).bind fun
      | .spell _ => none
      | text => some (.text text)
  let first :: additional := abilities | throw "source has no modeled battlefield abilities"
  return s.giveEmblem setup.player {first, additional, name := some face.name}

/-- Enumerate every observable prefix of the specified length. Only the position
differs between interchangeable copies in the pinned pregame fixture. -/
private def shuffledOrders (cards : List (Object Text)) : Nat → List (List Ref)
  | 0 => [cards.map Object.ref]
  | depth + 1 =>
    if cards.isEmpty then [[]] else
      let choices := cards.eraseDupsBy fun a b => {a.card with position := 0} == {b.card with position := 0}
      choices.flatMap fun o =>
        (shuffledOrders (cards.filter (·.ref != o.ref)) depth).map (o.ref :: ·)

set_option maxHeartbeats 500000 in
def Script.check (t : Script) : Except String (List (State Text)) := do
  let book := Library.book
  let s ← decodeState t.start
  let s ← t.startingEmblems.foldlM FixtureEmblem.add s
  for check in t.initialChecks do
    unless check.holds book s do throw s!"pre-game observation failed: {repr check}"
  let starts := match t.shuffledWindow with
    | none => [s]
    | some (p,depth) => (shuffledOrders (s.baseBoard.inZone (.library p)) depth).map (s.setLibraryOrder p)
  let starts := starts.map fun s => if t.beginFirstTurn then
    let board := s.board
    let requests := (board.inZone .battlefield).flatMap (·.entryCounters book)
    let stamp := s.nextEffectTimestamp
    let setup := requests.foldl (fun st req => (req.apply book board st stamp).1) s
    enterUntap setup .one 1
    else s
  t.steps.zipIdx.foldlM (init := starts) fun states (cmd, i) =>
    (do
      let branches ← states.mapM fun state => do
        if let .advance dest combat explore := cmd then return ← arrive book state dest combat explore t.beginFirstTurn
        if let .namedAnswer time p source answer := cmd then return ← namedSuccessors book state time p source answer
        if let .blockerAmounts time p blocker amounts := cmd then return ← blockerAmountSuccessors book state time p blocker amounts
        return [← runCommand book state t.beginFirstTurn cmd]
      return branches.flatten.eraseDups).mapError (fun e => s!"instruction {i+1}: {e}")

end Qedh.Tests.XMage
