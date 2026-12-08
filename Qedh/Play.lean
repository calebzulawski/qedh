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

private def preparePayment? (book : Rulebook α) (s : State α) (p : Player) (cost : Cost) : Option Payment :=
  let paying : Situation α := ⟨{s with window := .manaPayment p},s.board,p⟩
  let sources := paying.board.filterMap fun o =>
    let outputs := permittedOutputs paying book o
    if outputs.isEmpty then none else some (some o.ref, outputs)
  let pool := (s.mana p).map fun mana => (none, [mana])
  let cost := s.board.spendableMana book p cost
  Payment.choose? (cost.exact.map some ++ List.replicate cost.generic none) (pool ++ sources)

/-- Prepare a cast with a concrete payment. Floating mana is considered
first, then battlefield sources in board order. A caller can inspect that
move or supply its own payment to `act`. -/
def prepareCast? (book : Rulebook α) (s : State α) (p : Player) (card : Ref)
    (targets : List Target := []) (method : CastMethod := .ordinary) (choices : AnnouncementChoices := {}) (modes : ModeChoices := []) : Option Move := do
  guard s.window.inBasicPlay
  let v := (Situation.mk s s.board p).announce card targets (.byAction method) choices.x (modes := modes) (targetCounts := choices.targetCounts) (divisions := choices.divisions)
  let spell ← v.board.lookup {card with generation := card.generation + 1}
  let declarations := method.price.symbolChoices spell.values.face.cost choices.toCostChoices
  declarations.findSome? fun announced => do
    let action := Action.cast card targets method {choices with toCostChoices := announced} modes
    guard (isLegal book s p action)
    let cost ← v.fundableSpellMana? book spell method.price announced method.spending
    return .act p action (← preparePayment? book v.game p cost)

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
    let payment ← if cost.zoneCosts.isEmpty then preparePayment? book reserved p cost.mana
      else cost.findPayment? book reserved p source s.nextAbilityId
    return .act p action payment

/-- Prepare and check an exact declaration, including mana sources still
available after attackers have tapped. -/
def prepareCombat? (book : Rulebook α) (s : State α) (p : Player) (d : CombatDeclaration) : Option Move := do
  let action := match d with
    | .attackers attacks => Action.attackDefenders attacks
    | .blockers pairs => Action.block pairs
  guard (isLegal book s p action)
  let prepared := d.prepare s
  let cost := prepared.total.mana
  let payment ← if cost == {} then pure {} else preparePayment? book prepared.position p cost
  let move := Move.act p action payment
  guard (play? book s move).isSome
  return move

/-- A land play or special action printed on a card, with the payment it will use. -/
def prepareSpecialMove? (book : Rulebook α) (s : State α) (p : Player) (a : SpecialAction) : Option Move := do
  let candidates : List SpecialAction ← match a with
    | .playLand .. => pure [a]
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
  | payCost (player : Player) (requirement : CostRequirement) (cost : BoundCost)
  | finishUntap | payMana (player : Player) (cost : Cost)
  | priority (player : Player)
  | attackers (player : Player)
  | blockers (player : Player)
  | damage (player : Player)
  | castFromExile (player : Player) (card : Ref) (face : CastFace) (price : CastPrice)
  | castCardCopy (player : Player) (copy : Ref) (price : CastPrice)
  | playLand (player : Player) (land : Ref)
  | changeTargets (player : Player) (subject : StackId) (change : TargetChange) (optional : Bool) (current : List Target)
  | chooseAbilityCopyTargets (player : Player) (original : Nat) (current : List Target)
  | chooseCopyTargets (player : Player) (original : Ref) (current : List Target)
  | chooseLifeTotals (player : Player) (affected : List Player)
  | revealDraw (player : Player)
  | chooseDrawReplacement (player : Player) (options : List DrawRuleId)
  | chooseTokenReplacement (player : Player) (options : List ReplacementRuleId)
  | chooseDamageSource (player : Player) (options : List DamageSourceChoice)
  | chooseSticker (player : Player) (task : StickerTask) (options : List StickerId)
  | chooseSubtype (player : Player) (family : SubtypeFamily)
  | chooseAttachment (player : Player) (options : List AttachmentTarget)
  | orderEntryAttachments (player : Player) (indices : List Nat)
  | reselectDefenders (player : Player) (options : List (Ref × List Target)) (optional : Bool)
  | chooseDivision (player : Player) (offer : DivisionOffer)
  | selectObject (player : Player) (options : List Ref)
  | chooseEntryAttacker (player : Player) (blocker : Ref) (attackers : List Ref)
  | chooseEntryDefender (player : Player) (options : List Target)
  | chooseEntryForm (player : Player) (options : List EntryForm)
  | chooseCardName (player : Player) (options : List CardNameChoice)
  | chooseNamePosition (player : Player) (object : Ref) (wordCount : Nat)
  | chooseMana (player : Player) (options : List (List Mana))
  | offerSearch (player : Player) (zone : Zone)
  | findCards (player : Player) (options : SearchOptions)
  | scry (player : Player) (cards : List Ref)
  | findCardGroups (player : Player) (options : List SearchOptions)
  | shuffleOutcome (library : Player)
  | orderLibrary (player : Player) (cards : List Ref)
  | orderGraveyard (player : Player) (cards : List Ref)
  | discard (player : Player)
  | stateBased (batch : List StateBasedAction)
  | triggers (player : Player)
  | otherWindow (window : Window)
  | finished (outcome : Outcome)
  deriving DecidableEq, Repr

/-- The next decision or rules checkpoint in this position. SBAs and pending
triggers precede the opportunity to act at a priority window. -/
def decision (s : State α) (book : Rulebook α := .empty) : Decision := Id.run do
  if let some result := s.outcome then return .finished result
  if let some choice := s.tokenChoice then
    return .chooseTokenReplacement choice.current.creator (choice.current.options.map TokenOccurrence.id)
  if let some choice := s.drawChoice then
    return match choice.question with
      | .replace _ _ _ options => .chooseDrawReplacement choice.player options
      | .reveal _ => .revealDraw choice.player
  match s.window with
  | .resolving =>
    if let some prompt := s.resolutionPrompt then
      match prompt.question with
      | .payCost requirement cost .. => return .payCost prompt.owner requirement cost
      | .payMana cost .. => return .payMana prompt.owner cost
      | .playLand r => return .playLand prompt.owner r
      | .offerSearch plan _ => return .offerSearch prompt.owner plan.zone
      | .findCards search _ => return .findCards prompt.owner (search.options s.board)
      | .scry _ =>
        if let some (_,batch) := s.scryBatch? then return .scry prompt.owner batch.current.cards
        return .otherWindow .resolving
      | .findCardGroups .. => return .otherWindow .resolving
      | .shuffleOutcome library _ => return .shuffleOutcome library
      | .libraryOrder cards .. => return .orderLibrary prompt.owner cards
      | .graveyardOrder cards _ => return .orderGraveyard prompt.owner cards
      | .castFromExile r face price => return .castFromExile prompt.owner r face price
      | .castCardCopy r price => return .castCardCopy prompt.owner r price
      | .changeTargets id mode opt ts => return .changeTargets prompt.owner id mode opt ts
      | .copyAbilityTargets id ts => return .chooseAbilityCopyTargets prompt.owner id ts
      | .copyTargets r ts => return .chooseCopyTargets prompt.owner r ts
      | .redistributeLife players => return .chooseLifeTotals prompt.owner players
      | .drawChoice | .tokenCreation => return .otherWindow .resolving
      | .damageSource _ _ options => return .chooseDamageSource prompt.owner options
      | .sticker task ids _ => return .chooseSticker prompt.owner task ids
      | .subtype family _ => return .chooseSubtype prompt.owner family
      | .attachmentChoice options _ => return .chooseAttachment prompt.owner options
      | .attachmentOrder _ _ indices _ _ => return .orderEntryAttachments prompt.owner indices
      | .reselectDefenders creatures optional => return .reselectDefenders prompt.owner (s.reselectionOptions creatures) optional
      | .divide offer _ => return .chooseDivision prompt.owner offer
      | .selectObject options _ => return .selectObject prompt.owner options
      | .entryAttacker blocker options _ => return .chooseEntryAttacker prompt.owner blocker options
      | .entryDefender options .. => return .chooseEntryDefender prompt.owner options
      | .entryForm options _ => return .chooseEntryForm prompt.owner options
      | .cardName _ options _ => return .chooseCardName prompt.owner options
      | .namePosition task _ count _ => return .chooseNamePosition prompt.owner task.destination count
      | .manaOutput glyph => return .chooseMana prompt.owner (manaOutputs (some glyph) prompt.origin.announcedX)
    return .otherWindow .resolving
  | .priority _ => match s.priorityCheckpoint? book with
    | some (.stateBased batch) => return .stateBased batch
    | some (.stackTriggers p) => return .triggers p
    | some (.grant p) => return .priority p
    | none => return .otherWindow s.window
  | .turnAction =>
    match s.step with
    | .untap => return .finishUntap
    | .attackers => return .attackers s.active
    | .blockers => return .blockers s.active.opponent
    | .firstDamage | .damage => return .damage s.active
    | .cleanup => return .discard s.active
    | _ => return .otherWindow s.window
  | .assignBlockerDamage _ => return .damage s.active.opponent
  | .searching p _ =>
    if let some (_,search) := s.combinedSearchFor? p then return .findCardGroups p (search.options s.board)
    if let some options := s.searchOptionsFor? p then return .findCards p options
    return .otherWindow s.window
  | w => return .otherWindow w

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
  if time.before atNow then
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

/-- Only the order of simultaneous arrivals in the same graveyard needs a choice. -/
private def needsGraveOrder (s : State α) (batch : List StateBasedAction) : Bool :=
  let refs := (batch.filterMap fun | .die ref _ => some ref | _ => none).eraseDups
  let owners := refs.filterMap fun ref => s.cards[ref.slot]?.bind fun c => if c.counterDestination .graveyard == .graveyard then some c.owner else none
  !owners.Nodup

private def automatic (book : Rulebook α) (s : State α) (policy : CombatPolicy) (d : Decision) : Option Move := do
  match d with
  | .chooseDivision p offer =>
    let [only] := offer.options | none
    guard (offer.minimum == offer.maximum)
    let shares := [(only, offer.minimum)]
    guard (decide (offer.Legal shares))
    return .chooseDivision p shares
  | .chooseDrawReplacement p [id] => return .chooseDrawReplacement p id
  | .finishUntap => return .finishUntap
  | .priority p => return .act p .pass
  | .stateBased batch =>
    guard (!batch.any (fun | .legend .. => true | _ => false) && !needsGraveOrder s batch)
    return .stateBased []
  | .triggers p =>
    let [a] := s.waiting.filter (·.controller == p) | none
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

private def next (book : Rulebook α) (s : State α) (dest : Destination) (policy : CombatPolicy) : Except StopReason Move := do
  let d := decision s book
  if let .finished outcome := d then throw (.gameOver outcome)
  if let some reason := targetStatus s (.now s) d dest then throw reason
  let some m := automatic book s policy d | throw (.needsChoice d)
  return m

/-- Both players yield priority while advancing. Return the exact state and
move history on every exit, including a required choice or a skipped step.
The move budget bounds a single call; callers may resume from its result. -/
def advance (book : Rulebook α) (s : State α) (dest : Destination) (combat : CombatPolicy := .ask)
    (maxMoves : Nat := 512) : Progress α :=
  match next book s dest combat with
  | .error why => ⟨s, [], why⟩
  | .ok m => match maxMoves with
    | 0 => ⟨s, [], .moveLimit⟩
    | n + 1 => match play? book s m with
      | none => ⟨s, [], .rejected m⟩
      | some t =>
        let r := advance book t dest combat n
        { r with moves := m :: r.moves }

/-- The returned history witnesses every advance, including partial advances. -/
theorem advance_replay (book : Rulebook α) (s : State α) (dest : Destination)
    (combat : CombatPolicy) (maxMoves : Nat) :
    let r := advance book s dest combat maxMoves
    replay book s r.moves = some r.state := by
  induction maxMoves generalizing s with
  | zero =>
    rw [advance]
    cases next book s dest combat <;> rfl
  | succ n ih =>
    rw [advance]
    cases hn : next book s dest combat with
    | error => rfl
    | ok m =>
      cases h : play? book s m with
      | none => simp [h, replay]
      | some t =>
        simpa [replay, List.foldlM_cons, h] using ih t

def nextStep (book : Rulebook α) (s : State α) (combat : CombatPolicy := .ask) :=
  advance book s (.afterStep (.now s)) combat

def nextTurn (book : Rulebook α) (s : State α) (combat : CombatPolicy := .ask) :=
  advance book s (.atStep ⟨s.turn + 1, .upkeep⟩) combat

end Qedh.Play
