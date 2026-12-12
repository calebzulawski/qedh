import Qedh.Rules.CR608Resolution

namespace Qedh

/-- Internal interpretation of a procedure in one position. Only the offer
and the saved GameProcedure are exposed as data. The function interprets an
answer against that position and is never stored in the game. -/
private structure InputHandler (α : Type) where
  offered : ResolutionOffer
  respond : ResolutionAnswer → Option (State α)

private def offer (owner : Option Player) (request : ResolutionRequest)
    (respond : ResolutionAnswer → Option (State α)) : Option (InputHandler α) :=
  some ⟨⟨owner, request⟩, respond⟩

private def GameProcedure.inputHandler? [DecidableEq α] (book : Rulebook α) (s : State α) :
    GameProcedure α → Option (InputHandler α)
  | .finished _ | .openWindow _ => none
  | .damage choice _ => do
    let (p,options) ← choice.offer? s.active
    offer (some p) (.chooseDamageReplacement options) fun
      | .chooseDamageReplacement id shares => chooseDamageReplacement? book s p id shares
      | _ => none
  | .tokens choice _ =>
    let p := choice.current.creator
    offer (some p) (.chooseTokenReplacement (choice.current.options.map TokenOccurrence.id)) fun
      | .chooseTokenReplacement id => chooseTokenReplacement? book s p id
      | _ => none
  | .draw choice _ =>
    let p := choice.player
    match choice.question with
    | .replace _ _ _ options => offer (some p) (.chooseDrawReplacement options) fun
      | .chooseDrawReplacement id => chooseDrawReplacement? book s p id
      | _ => none
    | .reveal _ => offer (some p) .revealDraw fun
      | .chooseDrawReveal yes => chooseDrawReveal? book s p yes
      | _ => none
  | .searching p _ _ => do
    if let some (_,grouped) := s.combinedSearchFor? p then
      offer (some p) (.findCardGroups (grouped.options s.board)) fun
        | .findCardGroups groups => findCardGroups? book s p groups
        | _ => none
    else
      let options ← s.searchOptionsFor? p
      offer (some p) (.findCards options) fun
        | .findCards refs => findCards? book s p refs
        | _ => none
  | .instructions prompt =>
    let p := prompt.owner
    let instruction := fun (choice : InstructionChoice) =>
      offer (some p) choice.request fun answer => do
        guard (s.step != .untap)
        choice.resume? book s prompt answer
    match prompt.question with
    | .instructionChoice _ | .selectObject .. | .manaOutput _ => do
      instruction (← prompt.instructionChoice?)
    | .drawChoice | .tokenCreation | .damageReplacement | .findCardGroups _ => none
    | .payMana cost .. => offer (some p) (.payMana cost) fun
      | .answerManaPayment pay => answerManaPayment? book s p pay
      | .answerCost pay symbols zones => answerCost? book s p pay symbols zones
      | _ => none
    | .librarySplit .. => do
      let (_,action,batch) ← s.librarySplitBatch?
      offer (some p) (.librarySplit action batch.current.cards) fun
        | .splitLibrary split => chooseLibrarySplit? book s p split
        | .chooseScry split => chooseScry? book s p split
        | _ => none
    | .payCost requirement cost .. => offer (some p) (.payCost requirement cost) fun
      | .answerCost pay symbols zones => answerCost? book s p pay symbols zones
      | _ => none
    | .playLand r => offer (some p) (.playLand r) fun
      | .chooseLandPlay accept => chooseLandPlay? book s p accept
      | _ => none
    | .offerSearch plan _ => offer (some p) (.offerSearch plan.zone) fun
      | .acceptSearch yes => acceptSearch? book s p yes
      | _ => none
    | .findCards openSearch _ => offer (some p) (.findCards (openSearch.options s.board)) fun
      | .findCards refs => findCards? book s p refs
      | _ => none
    | .shuffleOutcome library _ => offer none (.shuffleOutcome library) fun
      | .shuffleOutcome order => shuffleOutcome? book s order
      | _ => none
    | .zoneMoveOrder batch => do
      let request ← match batch.options p .library, batch.options p .graveyard with
        | [], [] => none
        | library, [] => some (.orderLibrary library)
        | [], graveyard => some (.orderGraveyard graveyard)
        | library, graveyard => some (.orderZoneMoves library graveyard)
      offer (some p) request (orderZoneMove? book s p)
    | .libraryOrder cards .. => offer (some p) (.orderLibrary cards) fun
      | .orderLibrary order => orderLibrary? book s p order
      | _ => none
    | .graveyardOrder cards _ => offer (some p) (.orderGraveyard cards) fun
      | .orderGraveyard order => orderGraveyard? book s p order
      | _ => none
    | .castOfferedCard r zone face price castEffect others land =>
      offer (some p) (.castOfferedCard r zone face price castEffect others land) fun
      | .castOfferedCard ts pay choices modes chosen alternative =>
        castOfferedCard? book s p ts pay choices modes chosen alternative
      | .chooseLandPlay accept => chooseLandPlay? book s p accept
      | _ => none
    | .castCardCopy r price faces => offer (some p) (.castCardCopy r price faces) fun
      | .castCardCopy ts pay choices modes chosen alternative =>
        castCardCopy? book s p ts pay choices modes chosen alternative
      | _ => none
    | .changeTargets id mode opt ts => offer (some p) (.changeTargets id mode opt ts) fun
      | .changeTargets targets => chooseTargetChange? book s p targets
      | _ => none
    | .copyAbilityTargets id ts => offer (some p) (.chooseAbilityCopyTargets id ts) fun
      | .chooseCopyTargets targets => chooseCopyTargets? book s p targets
      | _ => none
    | .copyTargets r ts _ => offer (some p) (.chooseCopyTargets r ts) fun
      | .chooseCopyTargets targets => chooseCopyTargets? book s p targets
      | _ => none
    | .redistributeLife players => offer (some p) (.chooseLifeTotals players) fun
      | .chooseLifeTotals totals => chooseLifeTotals? book s p totals
      | _ => none
    | .destruction r options _ => offer (some p) (.chooseDestructionReplacement r options) fun
      | .chooseDestructionReplacement effect => chooseDestructionReplacement? book s p effect
      | _ => none
    | .damageSource _ _ options => offer (some p) (.chooseDamageSource options) fun
      | .chooseDamageSource source => chooseDamageSource? book s p source
      | _ => none
    | .sticker task ids _ => offer (some p) (.chooseSticker task ids) fun
      | .chooseSticker id => chooseSticker? book s p id
      | _ => none
    | .subtype family _ => offer (some p) (.chooseSubtype family) fun
      | .chooseSubtype spelling => chooseSubtype? book s p spelling
      | _ => none
    | .attachmentChoice options _ => offer (some p) (.chooseAttachment options) fun
      | .chooseAttachment host => chooseAttachment? book s p host
      | _ => none
    | .attachmentOrder _ _ indices _ _ => offer (some p) (.orderEntryAttachments indices) fun
      | .orderEntryAttachments order => orderEntryAttachments? book s p order
      | _ => none
    | .reselectDefenders creatures optional => offer (some p) (.reselectDefenders (s.reselectionOptions creatures) optional) fun
      | .reselectDefenders answers => chooseAttackDefenders? book s p answers
      | _ => none
    | .divide division _ => offer (some p) (.chooseDivision division) fun
      | .chooseDivision shares => chooseDivision? book s p shares
      | _ => none
    | .entryAttacker blocker options _ => offer (some p) (.chooseEntryAttacker blocker options) fun
      | .chooseEntryAttacker attacker => chooseEntryAttacker? book s p attacker
      | _ => none
    | .entryDefender options .. => offer (some p) (.chooseEntryDefender options) fun
      | .chooseEntryDefender target => chooseEntryDefender? book s p target
      | _ => none
    | .entryForm options _ => offer (some p) (.chooseEntryForm options) fun
      | .chooseEntryForm i => chooseEntryForm? book s p i
      | _ => none
    | .entryNumber bounds _ => offer (some p) (.chooseNumber bounds) fun
      | .chooseNumber n => chooseEntryNumber? book s p n
      | _ => none
    | .cardName _ options _ => offer (some p) (.chooseCardName options) fun
      | .chooseCardName spelling => chooseCardName? book s p spelling
      | _ => none
    | .color options _ => offer (some p) (.chooseColor options) fun
      | .chooseColor answer => chooseColor? book s p answer
      | _ => none
    | .namePosition task _ count _ => offer (some p) (.chooseNamePosition task.destination count) fun
      | .chooseNamePosition n => chooseNamePosition? book s p n
      | _ => none

/-- The public view of the pending procedure, including who supplies its input. -/
def State.resolutionOffer? [DecidableEq α] (s : State α) (book : Rulebook α) : Option ResolutionOffer :=
  (s.procedure.inputHandler? book s).map (·.offered)

/-- Answer one pending procedure. The same rule that exposes the request
selects the continuation, and a referee answer has no player. -/
def answerResolution? [DecidableEq α] (book : Rulebook α) (s : State α) (actor : Option Player)
    (input : ResolutionAnswer) : Option (State α) := do
  let handler ← s.procedure.inputHandler? book s
  guard (handler.offered.actor == actor)
  handler.respond input

/-- Every accepted reply was requested from exactly this player or referee.
This covers all existing and future procedures through the common interpreter. -/
theorem accepted_answer_was_offered [DecidableEq α] (book : Rulebook α) (s : State α)
    (accepted : answerResolution? book s actor input = some result) :
    ∃ request, s.resolutionOffer? book = some ⟨actor, request⟩ := by
  cases found : s.procedure.inputHandler? book s with
  | none => simp [answerResolution?, found] at accepted
  | some handler =>
    by_cases owner : handler.offered.actor = actor
    · exact ⟨handler.offered.request, by simp [State.resolutionOffer?, found, ← owner]⟩
    · simp [answerResolution?, found, owner, guard, failure] at accepted

end Qedh
