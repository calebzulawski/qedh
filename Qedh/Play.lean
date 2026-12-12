import Qedh.Rules.CR400ZoneViews
import Qedh.Rules

namespace Qedh.Play

/-- A point on the turn timeline. Turn numbers are game-wide. -/
structure Moment where
  turn : Nat
  step : TurnStep
  deriving DecidableEq, Repr

def Moment.now (s : State α) : Moment := ⟨s.turn, s.step⟩

def Moment.before (a b : Moment) : Bool :=
  a.turn < b.turn || (a.turn == b.turn && a.step.ctorIdx < b.step.ctorIdx)

structure Rejection where
  atMoment : Moment
  move : Move
  deriving DecidableEq, Repr

variable [DecidableEq α]

/-- Take exactly one checked transition, including system moves and choices. -/
def applyMove (book : Rulebook α) (s : State α) (move : Move) : Except Rejection (State α) :=
  match play? book s move with
  | some t => .ok t
  | none => .error ⟨.now s, move⟩

theorem applyMove_iff {book : Rulebook α} {s t : State α} {m : Move} :
    applyMove book s m = .ok t ↔ Transitions book s m t := by
  rw [← play_iff]
  unfold applyMove
  cases play? book s m <;> simp

/-- Perform a player's chosen action. Casts and activations can supply the exact payment. -/
def act (book : Rulebook α) (s : State α) (p : Player) (a : Action) (payment : Payment := {}) :=
  applyMove book s (.act p a payment)

def passWithAnnouncement (book : Rulebook α) (s : State α) (p : Player) :
    Except Rejection (PriorityPass α × State α) := do
  let next ← act book s p .pass
  return (describePass s p, next)

structure Response where
  actor : Player
  responding : StackId
  earlier : List StackId
  deriving DecidableEq, Repr

/-- CR 117.7. A response can refer to any object already on the stack.
Only a successful cast or activation made with priority qualifies. -/
def response? (book : Rulebook α) (s : State α) (move : Move) : Option Response := do
  let .act p action _ := move | none
  match action with | .cast .. | .activate .. => pure () | _ => none
  guard (s.priorityHolder? book == some p)
  let earlier := s.stack.map StackObject.id
  guard (!earlier.isEmpty)
  let next ← play? book s move
  let top ← next.stack.head?
  return ⟨p,top.id,earlier⟩

/-- Choose actual pool units and taps for a fixed mana price. CR 118.3 and 601.2g–h. -/
def preparePayment? (book : Rulebook α) (s : State α) (p : Player) (cost : Cost) : Option Payment :=
  let paying : Situation α := ⟨{s with window := .manaPayment p},s.board,p⟩
  paying.planMana? book cost

/-- Prepare a cast with a concrete payment. Floating mana is considered
first, then battlefield sources in board order. A caller can inspect that
move or supply its own payment to `act`. -/
def prepareCast? (book : Rulebook α) (s : State α) (p : Player) (card : Ref)
    (targets : List Target := []) (method : CastMethod := .ordinary) (choices : AnnouncementChoices := {})
    (modes : ModeChoices := []) (face : CastFace := .front) : Option Move := do
  guard s.procedure.allowsBasicPlay
  let before : Situation α := ⟨s, s.board, p⟩
  let original ← before.board.lookup card
  let announce := fun costs => before.announceCast? book original targets (.byAction method)
    {choices with toCostChoices := costs} modes face
  let v ← announce choices.toCostChoices
  let spell ← (v.proposedSpell? card).map ProposedSpell.spell
  let declarations := method.price.symbolChoices spell.values.face.cost choices.toCostChoices
  let declarations := declarations.flatMap (spell.spellAdditionSymbolChoices book)
  let declarations := declarations.flatMap spell.spliceSymbolChoices
  declarations.findSome? fun announced => do
    let action := Action.cast card targets method {choices with toCostChoices := announced} modes face
    guard (isLegal book s p action)
    let v ← if announced.spellAdditions == choices.spellAdditions && announced.splices == choices.splices
      then some v else announce announced
    let spell ← (v.proposedSpell? card).map ProposedSpell.spell
    let price ← v.spellCost? book spell method.price announced method.spending
    let payment ← if !v.needsSpellPaymentSearch spell price then preparePayment? book v.game p price.manaToSpend
      else v.findZoneSpellPayment? book spell targets price (some (s,card))
    return .act p action payment

/-- Build an activation using the announced targets and costs. Mana sources
reserved by tap costs are already tapped when the payment is selected. -/
def prepareActivation? (book : Rulebook α) (s : State α) (p : Player) (source : Ref) (index : Nat)
    (targets : List Target := []) (choices : AnnouncementChoices := {}) (mode := 0) (modes : Option (List Nat) := none) : Option Move := do
  let object ← s.board.lookup source
  let entry ← object.values.face.abilities[index]?
  let chosen ← (object.activationModes book entry)[mode]?
  (choices.toCostChoices.withSymbolPayments chosen.cost.mana.symbols).findSome? fun announced => do
    let choices := {choices with toCostChoices := announced}
    let action := Action.activate source index targets choices mode modes
    guard (isLegal book s p action)
    let (cost,reserved) ← activation? ⟨s,s.board,p⟩ book source index targets choices mode modes
    let payment ← if cost.needsPaymentSearch then cost.findPayment? book reserved p source
      else preparePayment? book reserved p cost.mana
    return .act p action payment

/-- Prepare and check an exact declaration, including mana sources still
available after attackers have tapped. -/
def prepareCombat? (book : Rulebook α) (s : State α) (p : Player) (d : CombatDeclaration)
    (choices : List CombatCostChoice := []) (order : List CombatPaymentPart := []) : Option Move := do
  let action := match d with
    | .attackers attacks => Action.attackDefenders attacks choices order
    | .blockers pairs => Action.block pairs choices order
  let payment ← (d.prepare s).payment? book p choices order
  let move := Move.act p action payment
  guard (play? book s move).isSome
  return move

/-- A land play or special action printed on a card, with the payment it will use. -/
def prepareSpecialMove? (book : Rulebook α) (s : State α) (p : Player) (a : SpecialAction) : Option Move := do
  let candidates : List SpecialAction ← match a with
    | .playLand .. => pure [a]
    | .unlockDoor r door choice => do
      let room ← s.board.lookup r
      let cost ← room.unlockPrice? door
      pure ((completeSymbolPayments 0 cost.symbols choice.symbols).map fun ps =>
        SpecialAction.unlockDoor r door {choice with symbols := ps})
    | .fromAbility r index prospectiveX choice => do
      let o ← s.board.lookup r
      let action ← o.specialAction? book index
      let symbols := (action.cost?.map (·.symbols)).getD []
      pure ((completeSymbolPayments choice.x symbols choice.symbols).map fun ps =>
        SpecialAction.fromAbility r index prospectiveX {choice with symbols := ps})
  candidates.findSome? fun proposed => do
    guard (isLegal book s p (.special proposed))
    let prepared ← prepareSpecial? book ⟨s,s.board,p⟩ proposed
    let payment ← match prepared.cost with
      | none => pure {}
      | some cost => preparePayment? book prepared.position p cost.mana
    return .act p (.special proposed) payment

inductive Decision where
  | resolution (actor : Option Player) (request : ResolutionRequest)
  | finishEnding
  | finishUntap
  | chooseUntap (player : Player) (offer : UntapOffer)
  | priority (player : Player)
  | attackers (player : Player)
  | blockers (player : Player)
  | damage (player : Player)
  | discard (player : Player)
  | stateBased (batch : List StateBasedAction)
  | triggers (player : Player)
  | otherWindow (window : Window)
  | finished (outcome : Outcome)
  deriving DecidableEq, Repr

@[match_pattern] abbrev Decision.payCost (player : Player) (requirement : CostRequirement) (cost : BoundCost) : Decision :=
  .resolution (some player) (.payCost requirement cost)
@[match_pattern] abbrev Decision.payMana (player : Player) (cost : Cost) : Decision :=
  .resolution (some player) (.payMana cost)
@[match_pattern] abbrev Decision.castOfferedCard (player : Player) (card : Ref) (zone : Zone)
    (face : CastFace) (price : CastPrice) (castEffect : CardCastEffect := .none)
    (otherFaces : List CastFace := []) (landOption : Bool := false) : Decision :=
  .resolution (some player) (.castOfferedCard card zone face price castEffect otherFaces landOption)
@[match_pattern] abbrev Decision.castFromExile (player : Player) (card : Ref) (face : CastFace) (price : CastPrice) : Decision :=
  .resolution (some player) (.castFromExile card face price)
@[match_pattern] abbrev Decision.castCardCopy (player : Player) (copy : Ref) (price : CastPrice)
    (faces : List CastFace := [.front]) : Decision :=
  .resolution (some player) (.castCardCopy copy price faces)
@[match_pattern] abbrev Decision.playLand (player : Player) (land : Ref) : Decision :=
  .resolution (some player) (.playLand land)
@[match_pattern] abbrev Decision.changeTargets (player : Player) (subject : StackId) (change : TargetChange) (optional : Bool) (current : List Target) : Decision :=
  .resolution (some player) (.changeTargets subject change optional current)
@[match_pattern] abbrev Decision.chooseAbilityCopyTargets (player : Player) (original : Nat) (current : List Target) : Decision :=
  .resolution (some player) (.chooseAbilityCopyTargets original current)
@[match_pattern] abbrev Decision.chooseCopyTargets (player : Player) (original : Ref) (current : List Target) : Decision :=
  .resolution (some player) (.chooseCopyTargets original current)
@[match_pattern] abbrev Decision.chooseLifeTotals (player : Player) (affected : List Player) : Decision :=
  .resolution (some player) (.chooseLifeTotals affected)
@[match_pattern] abbrev Decision.revealDraw (player : Player) : Decision :=
  .resolution (some player) (.revealDraw)
@[match_pattern] abbrev Decision.chooseDrawReplacement (player : Player) (options : List DrawRuleId) : Decision :=
  .resolution (some player) (.chooseDrawReplacement options)
@[match_pattern] abbrev Decision.chooseTokenReplacement (player : Player) (options : List ReplacementRuleId) : Decision :=
  .resolution (some player) (.chooseTokenReplacement options)
@[match_pattern] abbrev Decision.chooseDestructionReplacement (player : Player) (object : Ref) (options : List DestructionReplacement) : Decision :=
  .resolution (some player) (.chooseDestructionReplacement object options)
@[match_pattern] abbrev Decision.chooseDamageSource (player : Player) (options : List DamageSourceChoice) : Decision :=
  .resolution (some player) (.chooseDamageSource options)
@[match_pattern] abbrev Decision.chooseSticker (player : Player) (task : StickerTask) (options : List StickerId) : Decision :=
  .resolution (some player) (.chooseSticker task options)
@[match_pattern] abbrev Decision.chooseSubtype (player : Player) (family : SubtypeFamily) : Decision :=
  .resolution (some player) (.chooseSubtype family)
@[match_pattern] abbrev Decision.chooseAttachment (player : Player) (options : List AttachmentTarget) : Decision :=
  .resolution (some player) (.chooseAttachment options)
@[match_pattern] abbrev Decision.orderEntryAttachments (player : Player) (indices : List Nat) : Decision :=
  .resolution (some player) (.orderEntryAttachments indices)
@[match_pattern] abbrev Decision.reselectDefenders (player : Player) (options : List (Ref × List Target)) (optional : Bool) : Decision :=
  .resolution (some player) (.reselectDefenders options optional)
@[match_pattern] abbrev Decision.chooseDivision (player : Player) (offer : DivisionOffer) : Decision :=
  .resolution (some player) (.chooseDivision offer)
@[match_pattern] abbrev Decision.selectObject (player : Player) (options : List Ref) : Decision :=
  .resolution (some player) (.selectObject options)
@[match_pattern] abbrev Decision.selectHolders (player : Player) (offer : HolderGroupOffer) : Decision :=
  .resolution (some player) (.selectHolders offer)
@[match_pattern] abbrev Decision.chooseEntryAttacker (player : Player) (blocker : Ref) (attackers : List Ref) : Decision :=
  .resolution (some player) (.chooseEntryAttacker blocker attackers)
@[match_pattern] abbrev Decision.chooseEntryDefender (player : Player) (options : List Target) : Decision :=
  .resolution (some player) (.chooseEntryDefender options)
@[match_pattern] abbrev Decision.chooseEntryForm (player : Player) (options : List EntryForm) : Decision :=
  .resolution (some player) (.chooseEntryForm options)
@[match_pattern] abbrev Decision.chooseCardName (player : Player) (options : List CardNameChoice) : Decision :=
  .resolution (some player) (.chooseCardName options)
@[match_pattern] abbrev Decision.chooseColor (player : Player) (options : List ColorChoice) : Decision :=
  .resolution (some player) (.chooseColor options)
@[match_pattern] abbrev Decision.chooseNamePosition (player : Player) (object : Ref) (wordCount : Nat) : Decision :=
  .resolution (some player) (.chooseNamePosition object wordCount)
@[match_pattern] abbrev Decision.chooseMana (player : Player) (options : List (List Mana)) : Decision :=
  .resolution (some player) (.chooseMana options)
@[match_pattern] abbrev Decision.offerSearch (player : Player) (zone : Zone) : Decision :=
  .resolution (some player) (.offerSearch zone)
@[match_pattern] abbrev Decision.findCards (player : Player) (options : SearchOptions) : Decision :=
  .resolution (some player) (.findCards options)
@[match_pattern] abbrev Decision.scry (player : Player) (cards : List Ref) : Decision :=
  .resolution (some player) (.scry cards)
@[match_pattern] abbrev Decision.findCardGroups (player : Player) (options : List SearchOptions) : Decision :=
  .resolution (some player) (.findCardGroups options)
@[match_pattern] abbrev Decision.shuffleOutcome (library : Player) : Decision :=
  .resolution none (.shuffleOutcome library)
@[match_pattern] abbrev Decision.orderLibrary (player : Player) (cards : List Ref) : Decision :=
  .resolution (some player) (.orderLibrary cards)
@[match_pattern] abbrev Decision.orderGraveyard (player : Player) (cards : List Ref) : Decision :=
  .resolution (some player) (.orderGraveyard cards)
@[match_pattern] abbrev Decision.confirm (player : Player) (options : List Bool) : Decision :=
  .resolution (some player) (.confirm options)

/-- The next decision or rules checkpoint in this position. SBAs and pending
triggers precede the opportunity to act at a priority window. -/
def decision (s : State α) (book : Rulebook α := .empty) : Decision := Id.run do
  match s.procedure with
  | .finished result => return .finished result
  | .openWindow (.priority _) => match s.priorityCheckpoint? book with
    | some (.stateBased batch) => return .stateBased batch
    | some (.stackTriggers p) => return .triggers p
    | some (.grant p) => return .priority p
    | none => return .otherWindow s.window
  | .openWindow (.ending _) => return (s.stateBasedBatch? book).elim .finishEnding Decision.stateBased
  | .openWindow .turnAction =>
    match s.step.turnProcedure? with
    | some .untap =>
      let offer := s.untapOffer book
      return if offer.forced?.isSome then .finishUntap else .chooseUntap s.active offer
    | some .declareAttackers => return .attackers s.active
    | some .declareBlockers => return .blockers s.active.opponent
    | some .combatDamage => return .damage s.active
    | some .cleanup => return .discard s.active
    | _ => return .otherWindow s.window
  | .openWindow (.assignBlockerDamage _) => return .damage s.active.opponent
  | .openWindow w => return .otherWindow w
  | .damage .. | .tokens .. | .draw .. | .instructions .. | .searching .. =>
    if let some offer := s.resolutionOffer? book then return .resolution offer.actor offer.request
    return .otherWindow s.window

inductive Destination where
  | atStep (time : Moment)
  | afterStep (time : Moment)
  | priority (time : Moment) (player : Player)
  /-- A stable priority window with an empty stack in this step. -/
  | quiet (time : Moment)
  deriving DecidableEq, Repr

inductive CombatPolicy where
  | ask
  /-- Decline optional combat. A unique forced declaration can proceed. -/
  | decline
  deriving DecidableEq, Repr

inductive StopReason where
  | reached
  | needsChoice (decision : Decision)
  | gameOver (outcome : Outcome)
  | missed
  | moveLimit
  | rejected (move : Move)
  deriving DecidableEq, Repr

structure Progress (α : Type) where
  state : State α
  moves : List Move
  reason : StopReason
  deriving DecidableEq, Repr

private def targetStatus (s : State α) (atNow : Moment) (d : Decision) (destination : Destination) :
    Option StopReason := Id.run do
  let time := match destination with
    | .atStep t | .afterStep t | .priority t _ | .quiet t => t
  let repeats := time.turn == atNow.turn &&
    (s.turnPhases.plan.any (·.includesPhase (s.turnPhases.skipCombats s.active) time.step.phase) ||
     s.turnPhases.beginning.any (·.remaining.any (fun step => step.position == time.step)))
  if time.before atNow && !repeats then
    return some (match destination with | .afterStep _ => .reached | _ => .missed)
  if time != atNow then return none
  match destination with
  | .atStep _ => return some .reached
  | .priority _ p => return if d == .priority p then some .reached else none
  | .quiet _ =>
    if let .priority _ := d then
      if s.stack.isEmpty then return some .reached
    return none
  | .afterStep _ => return none

/-- Leaving a step can go backwards in the ordinary step order, or enter a
second main phase with the same name. An empty-stack pass ends the latter phase. -/
private def leftRequestedStep (dest : Destination) (s t : State α) (m : Move) : Bool :=
  match dest with
  | .afterStep time => time == .now s && (time != .now t ||
      (s.passed && s.stack.isEmpty && (match m with | .act _ .pass => true | _ => false)) ||
      (s.step == .untap && (match m with | .finishUntap | .chooseUntap .. => true | _ => false)))
  | _ => false

/-- Only the order of simultaneous arrivals in the same graveyard needs a choice. -/
private def needsGraveOrder (s : State α) (batch : List StateBasedAction) : Bool :=
  let refs := (batch.filterMap fun | .die ref _ => some ref | _ => none).eraseDups
  let board := s.board
  let owners := refs.filterMap fun ref => do
    guard (board.graveyardDestination ref == .graveyard)
    return (← board.lookup ref).card.owner
  !owners.Nodup

private def automatic (book : Rulebook α) (s : State α) (policy : CombatPolicy) (d : Decision) : Option Move := do
  match d with
  | .selectObject p [r] => return .selectObject p r
  | .chooseDivision p offer =>
    let [only] := offer.options | none
    guard (offer.minimum == offer.maximum)
    let shares := [(only, offer.minimum)]
    guard (decide (offer.Legal shares))
    return .chooseDivision p shares
  | .chooseDrawReplacement p [id] => return .chooseDrawReplacement p id
  | .finishEnding => return .finishEnding
  | .finishUntap => return .finishUntap
  | .priority p => return .act p .pass
  | .stateBased batch =>
    guard (!batch.any (fun | .legend .. | .regenerate _ _ (_ :: _ :: _) => true | _ => false) && !needsGraveOrder s batch)
    return .stateBased []
  | .triggers p =>
    let [a] := s.triggersToPlace.filter (·.controller == p) | none
    guard (!a.delayed.any fun d => !d.alternatives.isEmpty)
    let (choice, program) ← match a.program with
      | .fixed _ => some (none,a.program)
      | .awaitingModes _ =>
        let legal := a.program.triggerSelections.filter fun (m,prog) => m == some [] || s.triggerHasTargets a prog
        match legal with
        | [] => some (none,a.program)
        | [one] => some one
        | _ => none
      | .chosenModes .. => none
    let some bodies := program.bodies? | return .stackTriggers p [.plain a.id []]
    let schema := TargetSchema.ofBodies bodies
    if schema.slots.isEmpty then return .stackTriggers p [.mk a.id [] choice]
    let ctx := (s.pushAbility {a with program} []).targetContext
    if schema.slots.length == 1 && schema.slots.all (·.groupRange?.isNone) then
      match ctx.candidates.filter (fun t => schema.accepts ctx (.ability a.id) [t]) with
      | [] => return .stackTriggers p [.plain a.id []]
      | [t] => return .stackTriggers p [.mk a.id [t] choice]
      | _ => none
    else
      guard (!s.triggerHasTargets a program)
      return .stackTriggers p [.plain a.id []]
  | .attackers p =>
    let b := s.board
    if !attackRequirementsMet s b p [] then
      let d ← uniqueCombatSelection? (attackOptions b p) (fun d =>
        (policy != .decline || ((CombatDeclaration.attackers d).prepare s).charges.isEmpty) && isLegal book s p (.attackDefenders d))
      return ← prepareCombat? book s p (.attackers d)
    guard (policy == .decline || !b.any (fun o => canAttack b p o.ref))
    return .act p (.attack [])
  | .blockers p =>
    let b := s.board
    if !blockRequirementsMet s b [] then
      let d ← uniqueCombatSelection? (blockOptions s b) (fun d =>
        (policy != .decline || ((CombatDeclaration.blockers d).prepare s).charges.isEmpty) && isLegal book s p (.block d))
      return ← prepareCombat? book s p (.blockers d)
    guard (policy == .decline || !s.attackingCreatures.any (fun a => b.any (fun o => canBlock s b ⟨o.ref, a⟩)))
    return .act p (.block [])
  | .damage p =>
    return .act p (.damage (← forcedDamage? s))
  | _ => none

private def next (book : Rulebook α) (s : State α) (dest : Destination) (policy : CombatPolicy)
    (stopBefore : Decision → Bool) : Except StopReason Move := do
  let d := decision s book
  if let .finished outcome := d then throw (.gameOver outcome)
  if let some reason := targetStatus s (.now s) d dest then throw reason
  if stopBefore d then throw (.needsChoice d)
  let some m := automatic book s policy d | throw (.needsChoice d)
  return m

/-- Both players yield priority while advancing. Return the exact state and
move history on every exit, including a required choice or a skipped step.
The caller can intercept a decision before an automatic move answers it. -/
def advance (book : Rulebook α) (s : State α) (dest : Destination) (combat : CombatPolicy := .ask)
    (maxMoves : Nat := 512) (stopBefore : Decision → Bool := fun _ => false) : Progress α :=
  match next book s dest combat stopBefore with
  | .error why => ⟨s, [], why⟩
  | .ok m => match maxMoves with
    | 0 => ⟨s, [], .moveLimit⟩
    | n + 1 => match play? book s m with
      | none => ⟨s, [], .rejected m⟩
      | some t =>
        if leftRequestedStep dest s t m then ⟨t,[m],.reached⟩ else
          let r := advance book t dest combat n stopBefore
          { r with moves := m :: r.moves }

/-- The returned history witnesses every advance, including partial advances. -/
theorem advance_replay (book : Rulebook α) (s : State α) (dest : Destination)
    (combat : CombatPolicy) (maxMoves : Nat) (stopBefore : Decision → Bool := fun _ => false) :
    let r := advance book s dest combat maxMoves stopBefore
    replay book s r.moves = some r.state := by
  induction maxMoves generalizing s with
  | zero =>
    rw [advance]
    cases next book s dest combat stopBefore <;> rfl
  | succ n ih =>
    rw [advance]
    cases hn : next book s dest combat stopBefore with
    | error => rfl
    | ok m =>
      cases h : play? book s m with
      | none => simp [h, replay]
      | some t =>
        by_cases left : leftRequestedStep dest s t m = true
        · simp [replay, List.foldlM_cons, h, left]
        · simpa [replay, List.foldlM_cons, h, left] using ih t

def nextStep (book : Rulebook α) (s : State α) (combat : CombatPolicy := .ask) :=
  advance book s (.afterStep (.now s)) combat

def nextTurn (book : Rulebook α) (s : State α) (combat : CombatPolicy := .ask) :=
  advance book s (.atStep ⟨s.turn + 1, .upkeep⟩) combat

end Qedh.Play
