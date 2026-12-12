import Qedh.Rules.CR603Triggers
import Qedh.Rules.CR601Casting
import Qedh.ResolutionInput
import Qedh.Rules.CR608Instructions
import Qedh.Rules.CR701CombinedSearch
import Qedh.Rules.CR716Adventurer
import Qedh.Rules.CR721Omen

namespace Qedh

/-- Bind the selected paragraphs in printed order. Each target declaration
occupies one local slot even when it names zero or several recipients. -/
def AbilityBody.bindInstructions (targets : List TargetBinding) : List AbilityBody → Option (List BoundInstruction)
  | [] => if targets.isEmpty then some [] else none
  | body :: rest => do
    let bound ← TargetBindings.ofList? body.targetSlots (targets.take body.targetSlots.length)
    let later ← bindInstructions (targets.drop body.targetSlots.length) rest
    return body.instructions.map (fun op => ⟨body.targetSlots, op, bound, none⟩) ++ later

/-- Forgetting the bound values recovers every selected instruction, in
order, with the target declarations of its own paragraph. -/
theorem AbilityBody.bindInstructions_text (bodies : List AbilityBody) (targets : List TargetBinding)
    (text : List BoundInstruction) (bound : bindInstructions targets bodies = some text) :
    text.map (fun op => (⟨op.slots, op.op⟩ : Σ slots, Instruction slots)) =
      bodies.flatMap (fun body => body.instructions.map fun op => ⟨body.targetSlots, op⟩) := by
  induction bodies generalizing targets text with
  | nil =>
    simp only [bindInstructions] at bound
    split at bound <;> simp_all
  | cons body rest ih =>
    cases first : TargetBindings.ofList? body.targetSlots (targets.take body.targetSlots.length) with
    | none => simp [bindInstructions, first] at bound
    | some localTargets =>
      cases later : bindInstructions (targets.drop body.targetSlots.length) rest with
      | none => simp [bindInstructions, first, later] at bound
      | some remaining =>
        simp [bindInstructions, first, later] at bound
        subst text
        simp [List.map_map, Function.comp_def, ih _ _ later]

/-- The original declaration keeps its position when some or all members
become illegal. A group binds only the identities still legal at resolution. -/
def TargetSlot.recheck (slot : TargetSlot) (ctx : TargetContext α) (id : StackId) (ts : List Target) (shares : TargetDivision := []) : TargetBinding :=
  let legal := ts.filter (slot.memberSlot.accepts ctx id)
  match slot with
  | .divided .. => .division ((ts.zip shares).filter fun (t,_) => slot.memberSlot.accepts ctx id t)
  | .objectGroup .. => .objects (legal.filterMap fun | .object r => some r | _ => none)
  | .playerGroup _ => .players (legal.filterMap fun | .player p => some p | _ => none)
  | _ => .single legal.head?

theorem TargetSlot.recheck_objectGroup (range : TargetRange) (criterion : ObjectTargetCriterion)
    (ctx : TargetContext α) (id : StackId) (ts : List Target) (r : Ref) :
    (match (TargetSlot.objectGroup range criterion).recheck ctx id ts with
     | .objects rs => r ∈ rs | _ => False) ↔
      .object r ∈ ts ∧ (TargetSlot.oneObject criterion).accepts ctx id (.object r) = true := by
  simp only [recheck, memberSlot, List.mem_filterMap, List.mem_filter]
  constructor
  · rintro ⟨t, accepted, h⟩
    cases t <;> simp_all
  · intro h
    exact ⟨.object r, h, rfl⟩

/-- Pair the original positional shares with the current target identities
before removing illegal recipients. A lost share never moves to its neighbor. -/
def recheckGroups (ctx : TargetContext α) (id : StackId) :
    List (TargetSlot × List Target) → List TargetDivision → Option (List TargetBinding)
  | [], shares => if shares.isEmpty then some [] else none
  | (slot, ts) :: rest, shares => do
    match slot with
    | .divided .. =>
      let amounts :: later := shares | none
      guard (ts.length == amounts.length)
      return slot.recheck ctx id ts amounts :: (← recheckGroups ctx id rest later)
    | _ => return slot.recheck ctx id ts :: (← recheckGroups ctx id rest shares)

/-- CR 608.2b. Check targets once on resolution. Keep the original slot numbers
when individual targets are illegal. An object with only illegal targets fails to resolve. -/
def StackObject.resolutionText? [DecidableEq α] (origin : StackObject α) (book : Rulebook α) (s : State α) :
    Option (List BoundInstruction) := do
  guard (origin.interveningIfHolds s book)
  let bodies ← origin.bodies? book
  let targets := origin.targets
  let groups ← AbilityBody.bindTargets bodies targets origin.targetCounts
  let ctx := s.targetContext
  let bound ← recheckGroups ctx origin.id groups origin.divisions
  guard (targets.isEmpty || bound.any fun
    | .single t => t.isSome
    | .players ps => !ps.isEmpty
    | .objects rs => !rs.isEmpty
    | .division shares => !shares.isEmpty
    | .result _ | .number _ | .piles _ | .holders _ => false)
  AbilityBody.bindInstructions bound bodies

def resolveBodies [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α) :
    Option (State α) :=
  (origin.resolutionText? book s).map (Resolution.runInstructions book origin s)

/-- CR 608.2b/c. A successful resolution segment follows the complete
selected text with its checked targets, up to its next decision or the end. -/
theorem resolveBodies_iff_followsText [DecidableEq α] (book : Rulebook α) (s result : State α)
    (origin : StackObject α) :
    resolveBodies book s origin = some result ↔ ∃ text, origin.resolutionText? book s = some text ∧
      Resolution.FollowsText book origin s text result := by
  simp [resolveBodies, Resolution.followsText_iff]

/-- CR 608.2a. A false intervening clause stops every body, including modal
and targeted bodies, before any resolution choices or instructions. -/
theorem resolveBodies_of_failed_condition [DecidableEq α] (book : Rulebook α)
    (s : State α) (origin : StackObject α) (failed : origin.interveningIfHolds s book = false) :
    resolveBodies book s origin = none := by
  simp [resolveBodies, StackObject.resolutionText?, failed, guard]

/-- CR 608.2p. Observe the finished position with the identity, controller and
targets of the departing item. A failed resolution grants priority without
delivering a completion event. -/
def completeResolution [DecidableEq α] (book : Rulebook α) (s : State α) (item : StackObject α)
    (resolved : Bool) : State α :=
  let next := if resolved then
    match item with
    | .spell o =>
      let old := (s.resolutionDepartures.lookup o.ref).getD o
      recordEventOn book s.board s (.resolved (StackObject.spell old).resolutionEvent) [old]
    | .ability _ => recordEvent book s (.resolved item.resolutionEvent)
    else s.observeStateTriggers book
  let activePayments := next.spellPaymentObjects.filter fun (spell,_) =>
    next.cards[spell.slot]?.any fun c => !c.ceased && c.generation == spell.generation && c.place.zone c.owner == .stack
  {(next.finishInspections item.id).clearReflexiveScopes item.id with
    window := next.endingAfterResolution.elim (.priority s.active) Window.ending
    endingAfterResolution := none, resolutionDepartures := [], spellPaymentObjects := activePayments}

/-- An inset's final move can pause for a shuffle outcome. Once that move
has taken place, the saved spell reference can only finish the resolution. -/
def finishNonpermanentSpell [DecidableEq α] (book : Rulebook α) (s : State α)
    (spell : Ref) (resolved : Bool) : State α := Id.run do
  let some current := s.board.lookup spell | return s
  let destination := current.resolvedSpellDestination book resolved
  if resolved && destination == .graveyard then
    match current.card.castInset with
    | some .adventure => return recordCardDepartures book s (finishAdventure s current) [spell]
    | some .omen => return finishOmen book s current
    | _ => pure ()
  return recordCardDepartures book s (s.moveToTop spell destination) [spell]

def finishResolution [DecidableEq α] (book : Rulebook α) (s : State α)
    (top : StackObject α) (resolved : Bool) : State α := Id.run do
  if s.outcome.isSome then
    return {((s.endDurations top.id).finishInspections top.id).clearReflexiveScopes top.id with resolutionDepartures := []}
  if s.resolutionPrompt.isSome then return s.combineLibraryFinds
  let s := s.endDurations top.id
  let next := match top with
    | .ability e => { s with stackAbilities := s.stackAbilities.filter (·.ability.id != e.ability.id) }
    | .spell spell =>
      let permanent := spell.values.face.isPermanentSpell
      if resolved && permanent then
        let sneak := spell.sneakEntry?
        let finish := sneak.elim .finishSpell (fun receipt => .finishSpellAttacking receipt.defender)
        (enterDuringResolution? book s top spell.ref top.controller sneak.isSome finish).getD
          (recordCardDepartures book s (s.moveToTop spell.ref .graveyard) [spell.ref])
      else finishNonpermanentSpell book s spell.ref resolved
  return if next.resolutionPrompt.isSome then next else completeResolution book next top resolved

/-- CR 608.2n. Finishing an ability removes its own stack identity and
duration watches, then returns priority to the active player. This also
accounts for a failed intervening condition under CR 608.2a. -/
theorem finishResolution_ability [DecidableEq α] (book : Rulebook α) (s : State α)
    (entry : StackedAbility α) (resolved : Bool) (playing : s.outcome = none)
    (ready : s.resolutionPrompt = none) :
    finishResolution book s (.ability entry) resolved =
      completeResolution book {s.endDurations (.ability entry.ability.id) with
       stackAbilities := s.stackAbilities.filter (·.ability.id != entry.ability.id)} (.ability entry) resolved := by
  simp [finishResolution, playing, ready, State.endDurations, StackObject.id]
  split <;> simp_all

theorem finishResolution_nonpermanent [DecidableEq α] (book : Rulebook α) (s : State α)
    (spell : Object α) (resolved : Bool) (playing : s.outcome = none)
    (ready : s.resolutionPrompt = none) (kind : spell.values.face.isPermanentSpell = false) :
    let ended := s.endDurations (.spell spell.ref)
    let moved := finishNonpermanentSpell book ended spell.ref resolved
    finishResolution book s (.spell spell) resolved =
      if moved.resolutionPrompt.isSome then moved else
        completeResolution book moved (.spell spell) resolved := by
  simp [finishResolution, playing, ready, kind, StackObject.id]

/-- CR 608.2j. Checking a type or color reads exactly that characteristic.
Other types and colors on the same object can coexist with either match. -/
theorem ObjectFilter.specified_characteristic (b : Board α) (o : Object α) (c : Color) (t : CardType) :
    ((ObjectFilter.hasColor c).matches b o = true ↔ c ∈ o.values.face.colors) ∧
    ((ObjectFilter.hasType t).matches b o = true ↔ t ∈ o.values.face.types) := by
  simp [ObjectFilter.matches]

/-- CR 608. A resolution can suspend for an owner's choice before any
player receives priority or a state-based action is checked. -/
def resolveTop [DecidableEq α] (book : Rulebook α) (s : State α) (top : StackObject α) : State α :=
  let resolving := { s.beginDurations book top with window := .resolving, passed := false }
  let result := resolveBodies book resolving top
  finishResolution book (result.getD resolving) top result.isSome

private def resumeResolution [DecidableEq α] (book : Rulebook α) (s : State α)
    (prompt : ResolutionPrompt α) : State α :=
  let resumed := ({s.expireDurations with resolutionPrompt := none} : State α).observeStateTriggers book
  let result := Resolution.runInstructions book prompt.origin resumed prompt.remaining
  finishResolution book result prompt.origin true

private def promptFor? (s : State α) (p : Player) : Option (ResolutionPrompt α) := do
  let prompt ← s.resolutionPrompt
  guard (s.outcome.isNone && s.step != .untap && s.window == .resolving && prompt.owner == p)
  return prompt

/-- CR 118.3c, 118.13b. An obligatory payment can use any available symbol
choice. A player may decline to activate mana abilities to fund it. -/
def ResourcePrice.payableFromPool [DecidableEq α] (price : ResourcePrice) (x : Nat) (book : Rulebook α)
    (s : State α) (p : Player) : Bool :=
  (symbolAnnouncements x price.mana.symbols).any fun symbols =>
    (price.payment? x symbols true).any fun fixed =>
      decide (Payable (s.mana p) (s.board.spendableMana book p fixed.mana)) &&
        (payLife? book s p fixed.life).isSome

/-- The mandatory-payment check finds a price exactly when some choice of
symbols can be covered by the payer's existing pool and available life. -/
theorem ResourcePrice.payableFromPool_iff [DecidableEq α] (price : ResourcePrice) (x : Nat)
    (book : Rulebook α) (s : State α) (p : Player) :
    price.payableFromPool x book s p = true ↔
      ∃ symbols fixed, price.payment? x symbols true = some fixed ∧
        Payable (s.mana p) (s.board.spendableMana book p fixed.mana) ∧
        (payLife? book s p fixed.life).isSome = true := by
  simp only [ResourcePrice.payableFromPool, List.any_eq_true, Option.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨symbols, _, fixed, paid, available⟩
    exact ⟨symbols, fixed, paid, available⟩
  · rintro ⟨symbols, fixed, paid, available⟩
    have valid := ((price.payment_iff x symbols true).mp (by simp [paid])).2
    exact ⟨symbols, valid, fixed, paid, available⟩

/-- CR 118.3c, 118.12. A mandatory payment can fail without activating
mana abilities. If the current pool already suffices, the payer must pay. -/
def answerCost? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (choice : Option Payment) (symbols : List SymbolPayment := [])
    (zonePayments : List (Nat × Ref) := []) : Option (State α) := do
  let prompt ← promptFor? s p
  let (requirement, cost, yes, no_) ← match prompt.question with
    | .payMana mana yes no_ => some (.optional, BoundCost.resources {mana}, yes, no_)
    | .payCost requirement cost yes no_ => some (requirement, cost, yes, no_)
    | _ => none
  let (next, branch) ← match choice with
    | none => do
      guard (symbols.isEmpty && zonePayments.isEmpty)
      if requirement == .mandatory then
        let possible := match cost with
          | .resources price x => price.payableFromPool x book s p
          | .zonePayments source costs =>
            canPayResolvingZoneCosts book {s with resolutionPrompt := none} p source costs
          | .mill .. | .draw .. | .gainLife .. | .removeCounters .. | .sacrifice _ =>
            (cost.payFixed? book {s with resolutionPrompt := none} p (some prompt.origin)).isSome
        guard (!possible)
      pure (s,no_)
    | some payment => do
      let next ← match cost with
        | .resources price x => do
          guard zonePayments.isEmpty
          let fixed ← price.payment? x symbols true
          let funded ← payMana book {s with window := .manaPayment p} p fixed.mana payment
          payLife? book {funded with window := .resolving} p fixed.life
        | .zonePayments source costs => do
          guard (payment == {} && symbols.isEmpty)
          payResolvingZoneCosts? book {s with resolutionPrompt := none} p source costs zonePayments
        | .mill .. | .draw .. | .gainLife .. | .removeCounters .. | .sacrifice _ => do
          guard (payment == {} && symbols.isEmpty && zonePayments.isEmpty)
          cost.payFixed? book {s with resolutionPrompt := none} p (some prompt.origin)
      pure (next,yes)
  if next.drawChoice.isSome then return next.awaitDrawChoice prompt.origin (branch :: prompt.remaining)
  if let .mill .. := cost then
    if let some ordering := next.resolutionPrompt then
      if choice.isSome then return {next with resolutionPrompt := some {ordering with remaining := ordering.remaining ++ branch :: prompt.remaining}}
  return resumeResolution book next {prompt with remaining := branch :: prompt.remaining}

/-- Compatibility entry point for the mana-only payment decision. -/
def answerManaPayment? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (choice : Option Payment) : Option (State α) := do
  let some (.payMana ..) := s.resolutionPrompt.map ResolutionPrompt.question | none
  answerCost? book s p choice

def chooseLandPlay? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (accept : Bool) : Option (State α) := do
  let prompt ← promptFor? s p
  let (r, zone) ← match prompt.question with
    | .playLand r => some (r, none)
    | ResolutionQuestion.castOfferedCard r zone _ _ _ _ true => some (r, some zone)
    | _ => none
  if !accept then return resumeResolution book s prompt
  let o ← s.board.lookup r
  guard (zone.all (· == o.zone))
  let next ← playLandFrom? book ⟨{s with resolutionPrompt := none},s.board,p⟩ o (.resolving prompt.origin)
  if let some choice := next.resolutionPrompt then
    return {next with resolutionPrompt := some {choice with remaining := choice.remaining ++ prompt.remaining}}
  return resumeResolution book next prompt

def acceptSearch? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player) (accept : Bool) :
    Option (State α) := do
  let prompt ← promptFor? s p
  let .offerSearch plan body := prompt.question | none
  if !accept then return resumeResolution book s prompt
  return (beginSearch book s p plan prompt.origin body prompt.remaining).combineLibraryFinds

def findCards? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player) (found : List Ref) :
    Option (State α) := do
  let (prompt,search,body) ← s.currentSearch? p
  guard (decide ((search.options s.board).Legal found))
  return resumeResolution book {s with window := .resolving} {prompt with remaining := body.bind found :: prompt.remaining}

/-- CR 701.23h. All found cards are committed in one move. Their separate
instructions run in printed order, followed by the original shuffle. -/
def findCardGroups? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (groups : List (List Ref)) : Option (State α) := do
  let (prompt,search) ← s.combinedSearchFor? p
  guard (decide (CombinedSearch.Legal (search.options s.board) groups))
  return resumeResolution book {s with window := .resolving}
    {prompt with remaining := search.bind groups ++ prompt.remaining}

theorem findCardGroups_iff [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (current : s.combinedSearchFor? p = some (prompt,search)) (groups : List (List Ref)) :
    (findCardGroups? book s p groups).isSome = true ↔ CombinedSearch.Legal (search.options s.board) groups := by
  by_cases valid : CombinedSearch.Legal (search.options s.board) groups <;>
    simp [findCardGroups?,current,valid,guard]

/-- The public move accepts every legally sized selection from this searcher's
current options and rejects every other proposal. -/
theorem findCards_iff [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (options : SearchOptions) (shown : s.searchOptionsFor? p = some options) (found : List Ref) :
    (findCards? book s p found).isSome = true ↔ options.Legal found := by
  unfold State.searchOptionsFor? at shown
  cases h : s.currentSearch? p with
  | none => simp [h] at shown
  | some t =>
    obtain ⟨prompt,search,body⟩ := t
    simp [h] at shown
    subst options
    by_cases valid : (search.options s.board).Legal found <;> simp [findCards?,h,valid,guard]

private def answerLibrarySplit? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (choice : LibrarySplit) (prompt : ResolutionPrompt α) (action : LibrarySplitAction)
    (batch : PendingLibrarySplit) : Option (State α) := do
  guard (prompt.owner == p && decide (choice.Valid batch.current.cards))
  let cleared := {s with resolutionPrompt := none}
  let chosen := batch.chosen ++ [(batch.current,choice)]
  let (next,continuation) ← match action with
    | .scry => some (collectScry book cleared prompt.origin chosen batch.later, [])
    | .surveil => batch.after.map fun after =>
      let (next,arrived) := collectSurveil book cleared prompt.origin after chosen batch.later
      (next,[after.bind arrived])
  if let some other := next.resolutionPrompt then
    return {next with resolutionPrompt := some {other with remaining := prompt.remaining}}
  return resumeResolution book next {prompt with remaining := continuation ++ prompt.remaining}

/-- Accept one partition for either action. All participants answer before
any selected card moves or the suspended text resumes. -/
def chooseLibrarySplit? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (choice : LibrarySplit) : Option (State α) := do
  let (prompt,action,batch) ← s.librarySplitBatch?
  answerLibrarySplit? book s p choice prompt action batch

def chooseScry? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (choice : LibrarySplit) : Option (State α) := do
  let (prompt,batch) ← s.scryBatch?
  answerLibrarySplit? book s p choice prompt .scry batch

theorem chooseScry_iff [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player) (choice : LibrarySplit)
    (shown : s.scryBatch? = some (prompt,batch)) :
    (chooseScry? book s p choice).isSome = true ↔ prompt.owner = p ∧ choice.Valid batch.current.cards := by
  simp only [chooseScry?, shown, answerLibrarySplit?]
  by_cases ok : prompt.owner = p ∧ choice.Valid batch.current.cards
  · obtain ⟨actor,legal⟩ := ok
    simp [actor,legal,guard]
    split <;> rfl
  · simp [guard,ok]

/-- From every valid scry prompt the current player can always keep all
inspected cards in their previous order. -/
theorem State.scry_can_answer [DecidableEq α] (book : Rulebook α) (s : State α)
    (shown : s.scryBatch? = some (prompt,batch)) :
    (chooseScry? book s prompt.owner ⟨batch.current.cards,[]⟩).isSome = true :=
  (chooseScry_iff book s _ _ shown).mpr ⟨rfl,LibrarySplit.keep_all _⟩

def shuffleOutcome? [DecidableEq α] (book : Rulebook α) (s : State α) (order : List Ref) : Option (State α) := do
  let prompt ← s.resolutionPrompt
  guard (s.outcome.isNone && s.window == .resolving)
  let .shuffleOutcome owner held := prompt.question | none
  let next ← applyShuffle? book s ⟨prompt.owner,owner,prompt.origin.id,prompt.origin.controller⟩ held order
  return resumeResolution book next prompt

def orderLibrary? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player) (order : List Ref) :
    Option (State α) := do
  let prompt ← promptFor? s p
  let .libraryOrder cards position ordered rest := prompt.question | none
  guard (decide (order.Perm cards))
  let next := arrangeLibraryGroups book {s with resolutionPrompt := none} prompt.origin position (ordered ++ order) rest
  if let some more := next.resolutionPrompt then
    return {next with resolutionPrompt := some {more with remaining := prompt.remaining}}
  return resumeResolution book next prompt

/-- CR 404.3. The owner supplies the complete top-first order. -/
def orderGraveyard? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (order : List Ref) : Option (State α) := do
  let prompt ← promptFor? s p
  let .graveyardOrder cards use := prompt.question | none
  guard (decide (order.Perm cards))
  let cleared := {s with resolutionPrompt := none}
  let (next, nonlands) := match use with
    | .move => (finishMill book cleared cards order, 0)
    | .mill selected => (finishMill book cleared selected order, 0)
    | .millBatch selected ordered later body => (continueMill book cleared prompt.origin selected (ordered ++ order) later body, 0)
    | .discard refs ordered remaining => continueDiscard book cleared prompt.origin refs (ordered ++ order) none remaining
    | .discardCountingNonlands refs ordered remaining body =>
      continueDiscard book cleared prompt.origin refs (ordered ++ order) (some body) remaining
    | .sacrifice actor refs ordered remaining =>
      (continueSacrifice book cleared prompt.origin actor refs (ordered ++ order) remaining, 0)
  if let some more := next.resolutionPrompt then
    return {next with resolutionPrompt := some {more with remaining := prompt.remaining}}
  let prompt := match use with
    | .millBatch selected _ _ (some body) =>
      {prompt with remaining := body.bind (next.millArrivals selected) :: prompt.remaining}
    | .discardCountingNonlands _ _ _ body =>
      {prompt with remaining := body.bind nonlands :: prompt.remaining}
    | _ => prompt
  return resumeResolution book next prompt

/-- CR 101.4, 401.4, 404.3. Accept either pending order from the owner.
Finish the shared movement before resuming with its public arrivals. -/
def orderZoneMove? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (input : ResolutionAnswer) : Option (State α) := do
  let prompt ← promptFor? s p
  let .zoneMoveOrder batch := prompt.question | none
  let (zone, order) ← match input with
    | .orderLibrary order => some (OrderedZone.library, order)
    | .orderGraveyard order => some (OrderedZone.graveyard, order)
    | _ => none
  let accepted ← batch.answer? p zone order
  let (next, arrived) := continueZoneMoves book {s with resolutionPrompt := none} prompt.origin accepted
  if let some more := next.resolutionPrompt then
    return {next with resolutionPrompt := some {more with remaining := prompt.remaining}}
  return resumeResolution book next {prompt with remaining := batch.body.bind arrived :: prompt.remaining}

private def chooseOfferedFace? (offered : List CastFace) (answer : Option CastFace) : Option CastFace :=
  match answer, offered with
  | some face, options => if options.contains face then some face else none
  | none, [face] => some face
  | none, _ => none

private def CastPrice.instructedChoice? (price : CastPrice)
    (alternative : Option (CastAbilityLocation × StackCastAlternative)) : Option CastingChoice := do
  let some (location, permission) := alternative | return .byInstruction price
  guard (price == .printed)
  return .byAction (.usingAlternative location permission)

/-- Alternatives on the offered face that meet the conditions for an
instructed cast. Targets and payments are checked on the actual announcement. -/
def State.offeredStackAlternatives [DecidableEq α] (s : State α) (book : Rulebook α) (p : Player)
    (face : Option CastFace := none) : List (CastAbilityLocation × StackCastAlternative) := Id.run do
  let some prompt := promptFor? s p | return []
  let offered := match prompt.question with
    | .castOfferedCard ref _ first .printed _ rest _ => some (ref, first :: rest)
    | .castCardCopy ref .printed faces => some (ref, faces)
    | _ => none
  let some (ref, faces) := offered | return []
  let some selected := chooseOfferedFace? faces face | return []
  let v : Situation α := ⟨s,s.board,p⟩
  let some original := v.board.lookup ref | return []
  let announce := fun choice =>
    (v.announceCast? book original [] choice (face := selected)).bind (·.proposedSpell? ref)
  let some proposed := announce (.byInstruction .printed) | return []
  return (proposed.spell.stackAlternatives false ++ original.stackAlternatives true).filter fun (loc, permission) =>
    (announce (.byAction (.usingAlternative loc permission))).any (permission.allowsInstructedCast v loc original)

/-- CR 707.12. A permission during resolution bypasses ordinary cast timing.
Prohibitions, target legality, and payment still apply. The enclosing spell
finishes resolving before a player receives priority. -/
def castCardCopy? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (targets : Option (List Target)) (payment : Payment) (choices : AnnouncementChoices := {})
    (modes : ModeChoices := []) (face : Option CastFace := none)
    (alternative : Option (CastAbilityLocation × StackCastAlternative) := none) : Option (State α) := do
  let prompt ← promptFor? s p
  let .castCardCopy copy price offered := prompt.question | none
  let next ← match targets with
    | none => do
      guard (payment == {} && choices == {} && modes.isEmpty && face.isNone && alternative.isNone)
      pure s
    | some ts => do
      let o ← s.board.lookup copy
      guard (o.card.kind == .cardCopy && o.card.owner == p)
      let selected ← chooseOfferedFace? offered face
      let method ← price.instructedChoice? alternative
      commitCast book s p copy ts payment method choices selected modes (some (prompt.origin, .none))
  return resumeResolution book {next with window := .resolving} prompt

/-- CR 608.2g. The offer identifies a live card in its original zone.
Accepting it makes an ordinary casting announcement during resolution. -/
def castOfferedCard? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (targets : Option (List Target)) (payment : Payment) (choices : AnnouncementChoices := {})
    (modes : ModeChoices := []) (face : Option CastFace := none)
    (alternative : Option (CastAbilityLocation × StackCastAlternative) := none) : Option (State α) := do
  let prompt ← promptFor? s p
  let .castOfferedCard card zone first price castEffect others _ := prompt.question | none
  let next ← match targets with
    | none => do
      guard (payment == {} && choices == {} && modes.isEmpty && face.isNone && alternative.isNone)
      pure s
    | some ts => do
      let board := s.board
      let o ← board.lookup card
      guard (o.zone == zone && o.card.kind == .card)
      let selected ← chooseOfferedFace? (first :: others) face
      let method ← price.instructedChoice? alternative
      commitCast book s p card ts payment method choices selected modes (some (prompt.origin, castEffect))
  return resumeResolution book {next with window := .resolving} prompt

/-- The exile-specific entry point accepts only offers made from exile. -/
def castFromExile? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (targets : Option (List Target)) (payment : Payment) (choices : AnnouncementChoices := {})
    (modes : ModeChoices := []) (face : Option CastFace := none)
    (alternative : Option (CastAbilityLocation × StackCastAlternative) := none) : Option (State α) := do
  let some (.castOfferedCard _ .exile ..) := s.resolutionPrompt.map ResolutionPrompt.question | none
  castOfferedCard? book s p targets payment choices modes face alternative

/-- A declined optional change resumes the same resolution. A mandatory change
with no legal alternative was handled when the instruction was reached. -/
def chooseTargetChange? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (targets : Option (List Target)) : Option (State α) := do
  let prompt ← promptFor? s p
  let .changeTargets id mode optional _ := prompt.question | none
  let next ← match targets with
    | some chosen => changeStackTargets? book s id mode chosen
    | none => do
      guard optional
      pure s
  return resumeResolution book next prompt

def chooseCopyTargets? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (targets : List Target) : Option (State α) := do
  let prompt ← promptFor? s p
  if let .copyTargets r current (some batch) := prompt.question then
    guard (batch.remaining > 0 && batch.source.allowsTargets book s p targets)
    let chosen := targets :: batch.chosenRev
    if batch.remaining == 1 then
      let copied ← batch.source.placeBatch? book s p chosen.reverse
      return resumeResolution book copied prompt
    let question := ResolutionQuestion.copyTargets r current
      (some {batch with chosenRev := chosen, remaining := batch.remaining - 1})
    return {s with resolutionPrompt := some {prompt with question}}
  let original ← match prompt.question with
    | .copyTargets r _ none => some (.spell r)
    | .copyAbilityTargets id _ => some (.ability id)
    | _ => none
  let copied ← copyStackObject? book s original p (some targets)
  return resumeResolution book copied prompt

def chooseLifeTotals? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (assignment : List (Player × Int)) : Option (State α) := do
  let prompt ← promptFor? s p
  let .redistributeLife players := prompt.question | none
  let next ← redistributeLife? book s prompt.origin.sourceRef players assignment
  return resumeResolution book next prompt

/-- The affected player orders competing draw replacements. Turn draws can
pause before priority, and a resolving spell resumes its own continuation. -/
private def finishDrawChoice? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (apply : Option (State α)) : Option (State α) := do
  if s.window == .turnAction && s.step == .draw && s.resolutionPrompt.isNone then
    let next ← apply
    return if next.drawChoice.isSome || next.outcome.isSome then next else {next with window := .priority next.active}
  let prompt ← promptFor? s p
  let .drawChoice := prompt.question | none
  let next ← apply
  if next.drawChoice.isSome then return next.awaitDrawChoice prompt.origin prompt.remaining
  return resumeResolution book next prompt

def chooseDrawReplacement? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (id : DrawRuleId) := finishDrawChoice? book s p (applyDrawReplacement? book s p id)

def chooseDrawReveal? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (reveal : Bool) := finishDrawChoice? book s p (applyDrawReveal? book s p reveal)

def chooseDestructionReplacement? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (replacement : DestructionReplacement) : Option (State α) := do
  let prompt ← promptFor? s p
  let .destruction r options allowed := prompt.question | none
  guard (options.contains replacement)
  let next ← destroyPermanent? book s r replacement allowed
  return resumeResolution book next prompt

def chooseDamageReplacement? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (choice : DamageSelection) (shares : List (Nat × Nat)) : Option (State α) := do
  let next ← applyDamageReplacement? book s p choice shares
  if next.damageChoice.isSome then return next
  let some prompt := s.resolutionPrompt | return next
  return resumeResolution book next prompt

def chooseDamageSource? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (source : DamageSourceChoice) : Option (State α) := do
  let prompt ← promptFor? s p
  let .damageSource rule duration options := prompt.question | none
  guard (options.contains source && (s.damageSourceChoices book).contains source)
  let effect : ActiveDamageRule := {
    origin := prompt.origin.sourceRef, controller := prompt.origin.controller, rule, duration := duration.bindTurn s.turn,
    chosen := some source}
  let next := if duration.canBegin s prompt.origin then {s with damageRules := effect :: s.damageRules} else s
  return resumeResolution book next prompt

def chooseSubtype? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (spelling : String) : Option (State α) := do
  let prompt ← promptFor? s p
  let .subtype family object := prompt.question | none
  let chosen ← family.choose? spelling
  let remembered := s.edit object fun c => {c with chosenSubtypes := c.chosenSubtypes ++ [chosen]}
  return resumeResolution book remembered prompt

/-- Preserve the enclosing instruction continuation across successive as-entry
questions. A resolving permanent spell is committed exactly once. -/
private def continueAfterEntry [DecidableEq α] (book : Rulebook α) (next : State α)
    (prompt : ResolutionPrompt α) (afterEntry : EntryNameReturn) : State α :=
  if let some pending := next.resolutionPrompt then
    {next with resolutionPrompt := some {pending with remaining := prompt.remaining}}
  else match afterEntry with
    | .finishSpell | .finishSpellAttacking _ => completeResolution book next prompt.origin true
    | .resumeInstructions | .resumeWithAttachment _ | .enterBlocking _ | .enterAttacking _ | .enterWithCounters .. => resumeResolution book next prompt

/-- CR 616.1f. Check the actor and occurrence against the current creation
event. Keep the enclosing spell's remaining instructions through entry choices. -/
def chooseTokenReplacement? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (id : ReplacementRuleId) : Option (State α) := do
  let choice ← s.tokenChoice
  guard (s.outcome.isNone && s.window == .resolving && choice.current.creator == p)
  if let some prompt := s.resolutionPrompt then
    guard (prompt.owner == p)
    let .tokenCreation := prompt.question | none
  let selected ← choice.current.options.find? (·.id == id)
  guard ((s.tokenReplacements book p).contains selected)
  let cleared := {s with tokenChoice := none, resolutionPrompt := none, window := choice.previousWindow}
  let next := prepareTokenCreation book cleared (s.resolutionPrompt.map (·.origin)) choice.plan
    choice.ready (choice.current.applyRule selected :: choice.later)
  return match s.resolutionPrompt with
    | some prompt => continueAfterEntry book next prompt .resumeInstructions
    | none => next

def chooseAttackDefenders? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (answers : List Attack) : Option (State α) := do
  let prompt ← promptFor? s p
  let .reselectDefenders creatures optional := prompt.question | none
  let updated ← s.reselectDefenders? creatures answers optional
  return resumeResolution book (s.observeTransition updated) prompt

/-- Resume with the checked positional shares bound in the instruction's
lexical scope. Only the designated player may supply this resolution choice. -/
def chooseDivision? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (shares : List (Target × Nat)) : Option (State α) := do
  let prompt ← promptFor? s p
  let .divide offer body := prompt.question | none
  if valid : offer.LegalIn s.board shares then
    let op := body.bind shares valid.1.1
    return resumeResolution book s {prompt with remaining := op :: prompt.remaining}
  else none

/-- For any open division, the play operation accepts exactly the designated
player's legal allocations in an active resolution window. -/
theorem chooseDivision_iff [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (shares : List (Target × Nat)) (shown : s.resolutionPrompt = some prompt)
    (question : prompt.question = .divide offer body) :
    (chooseDivision? book s p shares).isSome = true ↔
      s.outcome.isNone = true ∧ s.step ≠ .untap ∧ s.window = .resolving ∧ prompt.owner = p ∧
      offer.LegalIn s.board shares := by
  by_cases window : s.outcome.isNone = true ∧ s.step ≠ .untap ∧ s.window = .resolving ∧ prompt.owner = p
  · obtain ⟨live,step,now,owner⟩ := window
    by_cases legal : offer.LegalIn s.board shares <;>
      simp [chooseDivision?, promptFor?, shown, live, step, now, owner, question, legal, guard]
  · have closed : promptFor? s p = none := by
      simp [promptFor?, shown, guard]
      intro live step now owner
      exact window ⟨by simp [live], step, now, owner⟩
    have rejected : chooseDivision? book s p shares = none := by simp [chooseDivision?, closed]
    rw [rejected]
    constructor
    · intro h; cases h
    · exact fun ⟨a,b,c,d,_⟩ => (window ⟨a,b,c,d⟩).elim

/-- Directly supplied positions can also contain the earlier symbolic mana
or object-selection prompts. Both denote the same typed procedure. -/
def ResolutionPrompt.instructionChoice? (prompt : ResolutionPrompt α) : Option InstructionChoice :=
  match prompt.question with
  | .instructionChoice choice => some choice
  | .manaOutput glyph => some (.produceMana (manaOutputs (some glyph) prompt.origin.announcedX))
  | .selectObject refs body => some (.bindObject refs body)
  | _ => none

def InstructionChoice.request : InstructionChoice → ResolutionRequest
  | .mana menu => .chooseMana menu.options
  | .object menu => .selectObject menu.options
  | .recordedObject menu => .selectObject menu.options
  | .objects offer _ => .selectObjects offer
  | .holders offer _ => .selectHolders offer
  | .yesNo menu => .confirm menu.options
  | .door menu => .chooseDoor menu.options
  | .number offer _ => .chooseNumber offer
  | .numberMenu menu => .chooseNumber (.oneOf menu.options)
  | .piles offer _ => .dividePiles offer

/-- Interpret one offered domain. Live-object menus recheck the incarnation.
Recorded-object menus choose from the identities already captured by the rule. -/
def InstructionChoice.bind? (choice : InstructionChoice) (s : State α) (input : ResolutionAnswer) :
    Option ChoiceContinuation := do
  match choice, input with
  | .mana menu, .chooseMana units => menu.select? units
  | .object menu, .selectObject r =>
    guard (s.board.lookup r).isSome
    menu.select? r
  | .recordedObject menu, .selectObject r => menu.select? r
  | .objects offer body, .selectObjects refs =>
    guard (offer.accepts refs && refs.all (s.board.lookup · |>.isSome))
    return .instructions [body.bind (offer.options.filter refs.contains)]
  | InstructionChoice.holders offer body, ResolutionAnswer.selectHolders selected =>
    let board := s.board
    guard (offer.accepts selected && selected.all (s.holderEligible board offer.requiresCounters))
    return .instructions [body.bind (offer.options.filter selected.contains)]
  | .yesNo menu, .confirm answer => menu.select? answer
  | InstructionChoice.door menu, ResolutionAnswer.chooseDoor selected => menu.select? selected
  | InstructionChoice.number offer body, ResolutionAnswer.chooseNumber n =>
    guard (offer.admits n)
    return .instructions [body.bind n]
  | .numberMenu menu, .chooseNumber n => menu.select? n
  | InstructionChoice.piles offer body, ResolutionAnswer.dividePiles groups =>
    guard (offer.accepts groups)
    guard (offer.objects.all (s.board.lookup · |>.isSome))
    return .instructions [body.bind groups]
  | _, _ => none

/-- CR 608.2d. Valid answers resume the same saved procedure. -/
def InstructionChoice.resume? [DecidableEq α] (choice : InstructionChoice) (book : Rulebook α)
    (s : State α) (prompt : ResolutionPrompt α) (input : ResolutionAnswer) : Option (State α) := do
  match ← choice.bind? s input with
  | .addMana units =>
    return resumeResolution book {s with mana := s.mana.set prompt.owner (units ++ s.mana prompt.owner)} prompt
  | .instructions branch =>
    return resumeResolution book s {prompt with remaining := branch ++ prompt.remaining}
  | ChoiceContinuation.changeDoor room change selected =>
    let next ← s.changeRoomDoor? book prompt.owner room change selected
    return resumeResolution book next prompt

def answerInstructionChoice? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (input : ResolutionAnswer) : Option (State α) := do
  let prompt ← promptFor? s p
  let choice ← prompt.instructionChoice?
  choice.resume? book s prompt input

def selectObject? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player) (r : Ref) :=
  answerInstructionChoice? book s p (.selectObject r)

def chooseEntryAttacker? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player) (attacker : Ref) : Option (State α) := do
  let prompt ← promptFor? s p
  let .entryAttacker blocker options use := prompt.question | none
  guard (options.contains attacker && p == s.active.opponent)
  let cleared := {s with resolutionPrompt := none}
  let pair := Block.mk blocker attacker
  match use with
  | .card r controller tapped names forms attachment startingLore colors =>
    let request := EntryNameReturn.enterBlocking (.specified (some attacker))
    let next ← enterAfterNames? book cleared prompt.origin r controller tapped request names forms attachment startingLore colors
    guard (blocker == r.next && next.enteringBlocks.contains pair)
    return continueAfterEntry book next prompt request
  | .tokens tokens selected rest =>
    let board := ({cleared with cards := cleared.cards ++ tokens}).board
    guard ((cleared.entryBlockOptions board blocker .choose).contains attacker)
    let next := chooseTokenBlocks book cleared tokens (some prompt.origin) board .choose (selected ++ [pair]) rest
    return continueAfterEntry book next prompt .resumeInstructions

def chooseEntryDefender? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player) (target : Target) : Option (State α) := do
  let prompt ← promptFor? s p
  let .entryDefender options entrant use := prompt.question | none
  guard (options.contains target && p == s.active)
  let cleared := {s with resolutionPrompt := none}
  match use with
  | .existing => return resumeResolution book (← cleared.assignAttack? entrant target) prompt
  | .entry (.card r controller tapped names forms attachment startingLore colors) =>
    guard (entrant == r.next && legalDefender s.board p target)
    let request := EntryNameReturn.enterAttacking (.specified (some target))
    let next ← enterAfterNames? book cleared prompt.origin r controller tapped request names forms attachment startingLore colors
    return continueAfterEntry book next prompt request
  | .entry (.tokens tokens selected rest) =>
    let board := ({cleared with cards := cleared.cards ++ tokens}).board
    guard ((cleared.entryAttackOptions board entrant .choose).contains target)
    let next := chooseTokenAttacks book cleared tokens (some prompt.origin) board .choose
      (selected ++ [⟨entrant,target⟩]) rest
    return continueAfterEntry book next prompt .resumeInstructions

def chooseAttachment? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player) (host : AttachmentTarget) : Option (State α) := do
  let prompt ← promptFor? s p
  let .attachmentChoice options use := prompt.question | none
  guard (options.contains host)
  let cleared := {s with resolutionPrompt := none}
  match use with
  | .move r =>
    let source ← s.board.lookup r
    guard (source.canAttach s.board host false s.playerProtections)
    return resumeResolution book (cleared.attachPermanent book r host) prompt
  | .card r controller tapped names forms afterEntry startingLore colors =>
    let next ← enterAfterNames? book cleared prompt.origin r controller tapped afterEntry names forms (some host) startingLore colors
    return continueAfterEntry book next prompt afterEntry
  | .tokens accepted c rest intent =>
    let slot := s.cards.length + accepted.length
    let o ← (s.deriveBoard (s.baseBoard ++ [c.baseObject slot])).lookup ⟨slot,0⟩
    let .ready (some link) := o.entryAttachment s.board (.specified (some host)) s.playerProtections | none
    let next := chooseTokenAttachments book cleared (some prompt.origin) intent (acceptToken book cleared accepted {c with attachment := some link}) rest
    return continueAfterEntry book next prompt .resumeInstructions

def orderEntryAttachments? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player) (order : List Nat) : Option (State α) := do
  let prompt ← promptFor? s p
  let .attachmentOrder tokens ordered indices later plan := prompt.question | none
  guard (decide (order.Perm indices))
  let next := orderTokenAttachments book {s with resolutionPrompt := none} tokens (some prompt.origin) plan (ordered ++ order) later
  return continueAfterEntry book next prompt .resumeInstructions

def chooseEntryForm? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player) (index : Nat) : Option (State α) := do
  let prompt ← promptFor? s p
  let .entryForm options use := prompt.question | none
  let form ← options[index]?
  let cleared := {s with resolutionPrompt := none}
  match use with
  | .entering r controller tapped names selected afterEntry =>
    let entered ← enterAfterNames? book cleared prompt.origin r controller tapped afterEntry names (selected ++ [index])
    return continueAfterEntry book entered prompt afterEntry
  | .tokens proposed i attachment =>
    let c ← proposed[i]?
    let stamped := c.entryForms ++ [(s.nextEffectTimestamp + c.entryForms.length,form)]
    let next := stageTokenEntry book cleared (proposed.set i {c with entryForms := stamped}) (some prompt.origin) attachment
    return continueAfterEntry book next prompt .resumeInstructions

def chooseEntryNumber? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player) (n : Nat) : Option (State α) := do
  let prompt ← promptFor? s p
  let .entryNumber offer use := prompt.question | none
  guard (offer.admits n)
  let cleared := {s with resolutionPrompt := none}
  match use with
  | .card r controller tapped names forms afterEntry host colors =>
    let entered ← enterAfterNames? book cleared prompt.origin r controller tapped afterEntry names forms host (some n) colors
    return continueAfterEntry book entered prompt afterEntry
  | .tokens proposed index plan =>
    let token ← proposed[index]?
    let next := stageTokenEntry book cleared (proposed.set index {token with startingLore := some n}) (some prompt.origin) plan
    return continueAfterEntry book next prompt .resumeInstructions

def chooseCardName? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (spelling : String) : Option (State α) := do
  let prompt ← promptFor? s p
  let .cardName test options use := prompt.question | none
  let canonical ← book.resolveName? test spelling
  guard (options.contains ⟨spelling,canonical⟩)
  match use with
  | .tokens proposed i remaining attachment link =>
    let token ← proposed[i]?
    let marked := proposed.set i (token.rememberName link canonical)
    match remaining with
    | next :: rest =>
      let question := tokenNameQuestion book marked next rest attachment
      return {s with resolutionPrompt := some {prompt with owner := next.chooser, question}}
    | [] => return continueAfterEntry book (chooseTokenAttachments book {s with resolutionPrompt := none} (some prompt.origin) attachment [] marked) prompt .resumeInstructions
  | .remember r =>
    let remembered := s.edit r fun c => c.rememberName prompt.origin.abilityLink? canonical
    return resumeResolution book remembered prompt
  | .enter r controller tapped supplied remaining afterEntry =>
    let names := supplied ++ [spelling]
    match remaining with
    | next :: rest =>
      let question := ResolutionQuestion.cardName next (book.cardNameChoices next) (.enter r controller tapped names rest afterEntry)
      return {s with resolutionPrompt := some {prompt with question}}
    | [] =>
      let entered ← enterAfterNames? book {s with resolutionPrompt := none} prompt.origin r controller tapped afterEntry names []
      return continueAfterEntry book entered prompt afterEntry

/-- CR 105.4, 608.2d and 614.1c. The same answer domain resumes a saved
instruction or supplies a witness for an individual entrant. -/
def chooseColor? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (answer : ColorChoice) : Option (State α) := do
  let prompt ← promptFor? s p
  let .color options use := prompt.question | none
  guard (options.contains answer)
  let cleared := {s with resolutionPrompt := none}
  match use with
  | .instructions menu =>
    let .instructions branch ← menu.select? answer | none
    return resumeResolution book s {prompt with remaining := branch ++ prompt.remaining}
  | .entering r controller tapped names forms colors afterEntry host startingLore =>
    let .color selected := answer | none
    let next ← enterAfterNames? book cleared prompt.origin r controller tapped afterEntry
      names forms host startingLore (colors ++ [selected])
    return continueAfterEntry book next prompt afterEntry
  | .tokens proposed i link plan =>
    let .color selected := answer | none
    let token ← proposed[i]?
    let marked := proposed.set i (token.rememberColor link selected)
    let next := stageTokenEntry book cleared marked (some prompt.origin) plan
    return continueAfterEntry book next prompt .resumeInstructions

def chooseSticker? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (choice : Option StickerId) : Option (State α) := do
  let prompt ← promptFor? s p
  let .sticker task options body := prompt.question | none
  guard (task.player == p)
  let some id := choice | do
    guard task.optional
    return resumeResolution book s prompt
  guard (options.contains id && task.eligible book s id)
  let sticker ← s.sticker? id
  if sticker.text.kind == .name then
    let obj ← s.board.lookup task.destination
    let count := (nameWords obj.values.face.rulesName).length
    return {s with resolutionPrompt := some {prompt with owner := obj.controllerOrOwner, question := .namePosition task id count body}}
  return resumeResolution book (← task.place? book s id none) {prompt with remaining := {body with chosenSticker := some id} :: prompt.remaining}

def chooseNamePosition? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (afterWords : Nat) : Option (State α) := do
  let prompt ← promptFor? s p
  let .namePosition task id count body := prompt.question | none
  let dest ← s.board.lookup task.destination
  guard (p == dest.controllerOrOwner && afterWords ≤ count)
  return resumeResolution book (← task.place? book s id (some afterWords)) {prompt with remaining := {body with chosenSticker := some id} :: prompt.remaining}

def chooseMana? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (units : List Mana) : Option (State α) :=
  answerInstructionChoice? book s p (.chooseMana units)

end Qedh
