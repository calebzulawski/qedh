import Qedh.Rules.CR301Artifacts
import Qedh.Rules.CR405Stack
import Qedh.Rules.CR115Targets
import Qedh.Rules.CR700Party

namespace Qedh

def GameEvent.player? : GameEvent → Option Player
  | .explored event => some event.player
  | .connived event => some event.player
  | .amassed event => some event.action.player
  | .proliferated event => some event.player
  | .resolvingCost payer _ => payer
  | .roomDoorsChanged event => some event.player
  | .phased _ _ controller => some controller
  | .tappedForSpellCost _ cause => some cause.payer
  | .resolved event | .becameTarget event _ => some event.controller
  | .spellCountered fact => some fact.controller
  | .cardsLeftGraveyards (first :: rest) => if rest.all (·.owner == first.owner) then some first.owner else none
  | .changedZones (first :: rest) => if rest.all (·.owner == first.owner) then some first.owner else none
  | .sacrificed p .. | .cardsMilled p _ | .cardsDiscarded p .. => some p
  | .stickerPlaced id .. => some id.owner
  | .countersChanged e => e.actor
  | .scried p .. | .surveilled p .. | .searched p _ => some p
  | .libraryShuffled e => some e.shuffler
  | .attackersDeclared p _ | .revealed p _ | .cardDrawn p .. | .stepBegan p .. | .tappedForMana p .. | .spellCast p .. | .spellCopied p _ | .castingManaSpent p .. | .tokenCreated p _ | .gainedLife p .. | .lostLife p .. => some p
  | .damageDealt (hit :: rest) | .damagePrevented ⟨_,hit :: rest⟩ => match hit.target with
    | .player p => if rest.all (·.target == .player p) then some p else none
    | _ => none
  | _ => none

/-- CR 608.2h. The generation determines identity. Only a request for information
may consult a snapshot, and that snapshot must belong to the same generation. -/
structure ObjectReference (α : Type) where
  ref : Ref
  lastKnown : Option (Object α) := none
  deriving DecidableEq, Repr

def ObjectReference.live? (reference : ObjectReference α) (board : Board α) := board.lookup reference.ref

def ObjectReference.information? (reference : ObjectReference α) (board : Board α) :=
  reference.live? board <|> reference.lastKnown.filter (·.ref == reference.ref)

theorem ObjectReference.information_of_live (reference : ObjectReference α) (b : Board α)
    (h : b.lookup reference.ref = some o) : reference.information? b = some o := by
  simp [information?,live?,h]

theorem ObjectReference.information_after_departure (b : Board α) (o : Object α)
    (gone : b.lookup o.ref = none) :
    let reference : ObjectReference α := ⟨o.ref, some o⟩
    reference.live? b = none ∧ reference.information? b = some o := by
  simp [information?,live?,gone]

/-- Consult the current stack entry as well as the captured origin. A departure can
occur partway through the ability's own resolution, including across a prompt. -/
def StackedAbility.lastKnown? (entry : StackedAbility α) (s : State α)
    (r : Ref) : Option (Object α) :=
  ((s.stackAbilities.find? (·.ability.id == entry.ability.id)).bind (·.ability.lastKnown.lookup r)) <|> entry.ability.lastKnown.lookup r

def StackObject.sourceReference (origin : StackObject α) (s : State α) : ObjectReference α :=
  ⟨origin.sourceRef, match origin with
    | .spell o => s.resolutionDepartures.lookup o.ref <|> some o
    | .ability e => e.lastKnown? s e.ability.source⟩

def StackObject.currentOrLastSource? (origin : StackObject α) (s : State α) : Option (Object α) :=
  (origin.sourceReference s).information? s.board

def ObjectOperand.reference? (s : State α) (origin : StackObject α) (targets : TargetBindings slots) :
    ObjectOperand slots → Option (ObjectReference α)
  | .onlyMember group => match group.read targets with | [r] => some ⟨r,s.resolutionDepartures.lookup r⟩ | _ => none
  | .source => some (origin.sourceReference s)
  | .specific r => some ⟨r,none⟩
  | .object slot => (slot.read targets).map (⟨·,none⟩)
  | .result localRef => (localRef.read targets).map fun r => ⟨r,s.resolutionDepartures.lookup r⟩
  | .attachedObject => do return ⟨← (← origin.currentOrLastSource? s).card.attachedTo,none⟩
  | .bearer type => do return ⟨(← (← origin.currentOrLastSource? s).bearer? s.board type).ref,none⟩
  | .mentioned which => do
    match origin with
    | .ability entry =>
      let ref ← which.ref? entry.ability
      return ⟨ref,entry.lastKnown? s ref⟩
    | .spell spell =>
      let .zonePayment component identity := which | none
      let declared ← spell.card.declaredCost
      let ref ← declared.paymentIdentity? component identity
      return ⟨ref, (s.paymentObjects spell.ref).lookup ref⟩
  | .enchantingAura which => do
    let .ability entry := origin | none
    let original ← which.reference? s origin targets
    let ref ← entry.ability.enchantingRef? original.ref
    return ⟨ref,entry.lastKnown? s ref⟩

def ObjectOperand.live? (s : State α) (origin : StackObject α) (targets : TargetBindings slots)
    (op : ObjectOperand slots) := (op.reference? s origin targets).bind (·.live? s.board)

def ObjectOperand.information? (s : State α) (origin : StackObject α) (targets : TargetBindings slots)
    (op : ObjectOperand slots) := (op.reference? s origin targets).bind (·.information? s.board)

def SinglePlayer.resolve (s : State α) (origin : StackObject α) (targets : TargetBindings slots) : SinglePlayer slots → Option Player
  | .controller => some origin.controller
  | .specified p => some p
  | .opponentOf who => (who.resolve s origin targets).map Player.opponent
  | .ownerOf .source => ((origin.currentOrLastSource? s).map (·.card.owner)) <|>
      ((s.cards[origin.sourceRef.slot]?).map (·.owner))
  | .defendingPlayerOf attacker => do
    let r ← attacker.reference? s origin targets
    return ← s.defendingPlayerFor? r.ref
  | .protectorOf object => (object.information? s origin targets).bind (·.card.protector)
  | .ownerOf object => (object.information? s origin targets).map (·.card.owner)
  | .controllerOfObject object => (object.information? s origin targets).bind (·.values.controller)
  | .enchantedPlayer => do
    let .player p := (← (← origin.currentOrLastSource? s).card.attachment).target | none
    return p
  | .target i => i.read targets
  | .controllerOf i => do (← s.board.lookup (← i.read targets)).values.controller
  | .stackController i => do return (← s.targetContext.lookup (← i.read targets)).controller
  | .attackedPlayer => do
    let .ability a := origin | none
    let .trigger _ event _ := a.ability.origin | none
    let .player p ← event.attackedDefender? | none
    return p
  | .triggeringPlayer => do
    let .ability a := origin | none
    let .trigger _ event _ := a.ability.origin | none
    event.player?

/-- CR 608.2k. For any mentioned object, looking it up again uses only its
identity. The cost filter and triggering condition are checked at their own times. -/
theorem ObjectOperand.mentioned_live (s : State α) (entry : StackedAbility α)
    (env : TargetBindings slots) (which : AbilityMention) (named : which.ref? entry.ability = some r) :
    (ObjectOperand.mentioned which).live? s (.ability entry) env = s.board.lookup r := by
  simp [live?,reference?,named,ObjectReference.live?]

/-- CR 603.6. A trigger can act on the first public arrival precisely while
that generation still exists, regardless of its last known information. -/
theorem ObjectOperand.eventArrival_live (s : State α) (entry : StackedAbility α)
    (env : TargetBindings slots) (r : Ref) (named : entry.ability.origin.publicArrival? = some r) :
    ObjectOperand.eventArrival.live? s (.ability entry) env = s.board.lookup r := by
  simp [live?,reference?,AbilityMention.ref?,named,ObjectReference.live?]

/-- Compatibility with the original damage-dealer information query. -/
abbrev DamageDealer.object? (s : State α) (origin : StackObject α) (targets : TargetBindings slots)
    (op : DamageDealer slots) := op.information? s origin targets

/-- CR 400.7/400.7j. Binding “that card” preserves the announced target's
identity. Even within the continuation the original target stays stale. -/
theorem ObjectOperand.target_stays_stale (s : State α) (origin : StackObject α) (env : TargetBindings slots)
    (target : TargetRef slots .object) (chosen : target.read env = some old)
    (moved : s.publicSuccessor? old = some next) :
    (ObjectOperand.object target.weaken).live? s origin (env.bindObject (some next)) = none := by
  simp [live?,reference?,ObjectReference.live?,chosen,s.stale_of_publicSuccessor old next moved]

/-- CR 608.2h. Every trigger whose named object has left can still read the
retained characteristics, while operations on that same reference find no live object. -/
theorem ObjectOperand.departed_event_subject (s : State α) (entry : StackedAbility α) (env : TargetBindings slots)
    (o : Object α) (named : entry.ability.origin.subject? = some o.ref) (gone : s.board.lookup o.ref = none)
    (saved : entry.lastKnown? s o.ref = some o) :
    ObjectOperand.eventSubject.live? s (.ability entry) env = none ∧
      ObjectOperand.eventSubject.information? s (.ability entry) env = some o := by
  simp [live?,information?,reference?,AbilityMention.ref?,named,saved,ObjectReference.live?,ObjectReference.information?,gone]

def AttachmentRecipient.resolve (s : State α) (origin : StackObject α) (targets : TargetBindings slots) :
    AttachmentRecipient slots → Option AttachmentTarget
  | .object which => (which.live? s origin targets).map (fun o => .object o.ref)
  | .player which => (which.resolve s origin targets).map AttachmentTarget.player

/-- CR 107.3n. Only a creator that had X in its own cost supplies a cost
announcement to the delayed ability it creates. -/
def AbilityInstance.costX (a : AbilityInstance α) : Nat :=
  match a.origin with
  | .activation .. => (a.declaredCost.map (·.choices.x)).getD 0
  | _ => 0

def StackObject.costX : StackObject α → Nat
  | .spell o => o.card.announcedX
  | .ability entry => entry.ability.costX

def AbilityInstance.announcedX (a : AbilityInstance α) : Nat :=
  match a.origin with
  | .activation .. => a.costX
  | _ => a.inheritedX

/-- CR 107.3k/m/n. The stack instance carries the value its text can use,
including after the source changes zones or another instance is announced. -/
def StackObject.announcedX : StackObject α → Nat
  | .spell o => o.card.announcedX
  | .ability entry => entry.ability.announcedX

/-- CR 107.3k. Pushing another instance adds precisely its own X and
preserves every previous ability's X, including instances from the same source. -/
theorem State.pushAbility_announcedXs (s : State α) (a : AbilityInstance α) (targets : List Target) :
    ((s.pushAbility a targets).stackAbilities.map (fun entry => (StackObject.ability entry).announcedX)) =
      a.announcedX ::
        s.stackAbilities.map (fun entry => (StackObject.ability entry).announcedX) := by
  simp [State.pushAbility, State.makeRoomAtTop, StackObject.announcedX, List.map_map, Function.comp_def]

/-- CR 107.1–2. Intermediate arithmetic stays signed. Operations that need a
quantity (damage, counters or units of mana) convert at their own boundary. -/
def NumberExpr.eval (s : State α) (origin : StackObject α) (targets : TargetBindings slots) (expr : NumberExpr slots) (chosen : Option StickerId := none) : Int :=
  match expr with
  | .bound slot => slot.read targets
  | .constant n => n
  | .announcedX => origin.announcedX
  | .stickerValue subject metric =>
    match subject with
    | .onObject obj => ((obj.information? s origin targets).toList.flatMap (·.card.stickers)).map (·.printed.text.measure metric) |>.sum
    | .chosen | .triggering =>
      let id := match subject, origin with
        | .chosen, _ => chosen
        | .triggering, .ability a => match a.ability.origin with | .trigger _ (.stickerPlaced id ..) _ => some id | _ => none
        | _, _ => none
      ((id.bind s.sticker?).map (·.text.measure metric)).getD 0
  | .groupQuantity objects q =>
    let board := s.board
    ((objects.read targets).filterMap fun r => ((board.lookup r <|> s.resolutionDepartures.lookup r).map q.eval)).sum
  | .objectQuantity obj q => ((obj.information? s origin targets).map q.eval).getD 0
  | .powerOf who => ((who.information? s origin targets).bind (·.stat? .power)).getD 0
  | .statOf who axis view => ((who.information? s origin targets).bind (·.stat? axis view)).getD 0
  | .lifeTotal who => ((who.resolve s origin targets).map s.life.get).getD 0
  | .handSize who => ((who.resolve s origin targets).map (fun p => (s.board.handCards p).length)).getD 0
  | .partySize who => ((who.resolve s origin targets).map s.board.partySize).getD 0
  | .countObjects filter =>
    let board := s.board
    (board.filter (filter.matches board)).length
  | .countControlled who filter => Id.run do
    let some p := who.resolve s origin targets | return 0
    let board := s.board
    return (board.filter fun o => o.zone == .battlefield && o.values.controller == some p && filter.matches board o).length
  | .manaInPool who kind => ((who.resolve s origin targets).map fun p => (s.mana p).count kind).getD 0
  | .manaSpentToCastSource kind =>
    let units := ((origin.currentOrLastSource? s).map (·.card.manaSpentToCast)).getD []
    match kind with | none => units.length | some mana => units.count mana
  | .creatureDeathsThisTurn => s.creatureDeathsThisTurn
  | .permanentsToGraveyardThisTurn => s.permanentsToGraveyardThisTurn
  | .priorSpellCasts who => match origin with
    | .ability entry => match entry.ability.origin with
      | .trigger _ (.spellCast _ _ prior) _ =>
        (([Player.one, .two].filter (who.includes origin.controller)).map prior.get).sum
      | _ => 0
    | _ => 0
  | .eventAmount => match origin with
    | .ability e => match e.ability.origin with
      | .trigger _ (.damageDealt hits) _ => (hits.map (·.amount)).sum
      | .trigger _ (.damagePrevented event) _ => (event.prevented.map (·.amount)).sum
      | .trigger _ (.cardsMilled _ cards) _ | .trigger _ (.cardsLeftGraveyards cards) _ | .trigger _ (.cardsDiscarded _ cards _) _ => cards.length
      | .trigger _ (.surveilled _ _ cards) _ => cards.length
      | .trigger _ (.excessDamageDealt _ n _) _ => n
      | .trigger _ (.countersChanged e) _ => max e.after e.before - min e.after e.before
      | .trigger _ (.loreAdvanced e) _ => e.after - e.before
      | .trigger _ (.gainedLife _ n _) _ | .trigger _ (.lostLife _ n _) _ => n
      | _ => 0
    | _ => 0
  | .add a b => a.eval s origin targets chosen + b.eval s origin targets chosen
  | .multiply a b => a.eval s origin targets chosen * b.eval s origin targets chosen
  | .divide a d round =>
    if d == 0 then 0 else
      let n := a.eval s origin targets chosen
      match round with
      | .down => n / d
      | .up => -((-n) / d)

/-- Reading a sampled quantity is independent of the state and stack object
at the later read, including after resolution resumes. -/
theorem NumberExpr.eval_sampled (later : State α) (origin : StackObject α) (env : TargetBindings slots)
    (value : Int) (sticker : Option StickerId) :
    (NumberExpr.bound .boundNumber).eval later origin (env.bindNumber value) sticker = value := rfl

end Qedh
