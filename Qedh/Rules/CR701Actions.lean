import Qedh.Rules.CR701Destruction
import Qedh.Rules.CR405Stack
import Qedh.Rules.CR701Mill

namespace Qedh

/-- CR 701.21a. Only the specified player's current permanents can be sacrificed. -/
def sacrificable (before : Board α) (p : Player) (refs : List Ref) : List Ref :=
  refs.eraseDups.filter fun r => (before.lookup r).any fun o => o.zone == .battlefield && o.values.controller == some p

theorem mem_sacrificable_iff (before : Board α) (p : Player) (refs : List Ref) (r : Ref) :
    r ∈ sacrificable before p refs ↔ r ∈ refs ∧
      (before.lookup r).any (fun o => o.zone == .battlefield && o.values.controller == some p) = true := by
  simp [sacrificable, mem_eraseDups]

def sacrificePermanents [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player) (refs : List Ref)
    (topFirst : List Ref := []) : State α :=
  let before := s.board
  let leaving := sacrificable before p refs
  let moved := moveGroupToGraveyard s before leaving topFirst
  recordDepartures book before (moved.rememberSources before leaving) leaving (some p)

def continueSacrifice [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (p : Player) (refs ordered : List Ref) : List (Player × List Ref) → State α
  | [] => sacrificePermanents book s p refs ordered
  | (owner, cards) :: remaining =>
    {s with resolutionPrompt := some ⟨owner, .graveyardOrder cards (.sacrifice p refs ordered remaining), origin, []⟩}

def sacrificeDuringResolution [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (p : Player) (refs : List Ref) : State α :=
  let board := s.board
  let leaving := sacrificable board p refs
  continueSacrifice book s origin p leaving [] (graveyardOrders s.active board leaving)

def discardable (board : Board α) (refs : List Ref) : List Ref :=
  refs.eraseDups.filter fun r => (board.lookup r).any fun o =>
    o.card.kind == .card && o.zone == .hand o.card.owner

/-- CR 701.9a. Each player discards only live cards in their own hand. For
a simultaneous discard, all observers see the completed move. The supplied
top-first graveyard order never changes which cards a player discarded. -/
def State.discardTogether [DecidableEq α] (s : State α) (book : Rulebook α) (refs : List Ref)
    (topFirst : List Ref := []) (cause : DiscardCause := .ordinary) : State α := Id.run do
  if refs.isEmpty then return s
  let before := s.board
  return moveAndRecordByOwner book s before (discardable before refs) topFirst (.discard cause)

def State.discardCard [DecidableEq α] (s : State α) (r : Ref) (book : Rulebook α := .empty) : State α :=
  s.discardTogether book [r]

/-- CR 701.9c. Check the last hand characteristics of actual discards.
An unrevealed card moved to a hidden destination contributes no characteristics. -/
def countDiscardedNonlands (s : State α) (before : Board α) (receipts : List CardDeparture) : Nat :=
  (receipts.filter fun receipt =>
    (receipt.destination.isPublic || s.hasRevealGrant receipt.card) &&
      (before.lookup receipt.card).any (fun object => !object.values.face.types.contains .land)).length

def continueDiscard [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (refs ordered : List Ref) (after : Option NumberBody) : List (Player × List Ref) → State α × Nat
  | [] =>
    let before := s.board
    let (next, receipts) := moveAndRecordByOwnerReporting book s before (discardable before refs) ordered (.discard .ordinary)
    (next, if after.isSome then countDiscardedNonlands s before receipts else 0)
  | (owner,cards) :: later =>
    let use := match after with
      | none => GraveyardOrderUse.discard refs ordered later
      | some body => .discardCountingNonlands refs ordered later body
    ({s with resolutionPrompt := some ⟨owner, .graveyardOrder cards use, origin, []⟩}, 0)

def prepareDiscard [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (refs : List Ref) (after : Option NumberBody) : State α × Nat :=
  let board := s.board
  let leaving := discardable board refs
  continueDiscard book s origin leaving [] after (graveyardOrders s.active board leaving)

def discardDuringResolution [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (refs : List Ref) : State α :=
  (prepareDiscard book s origin refs none).1

/-- CR 701.9b. The affected player normally chooses the hand card on
resolution. A stated chooser may make the same decision for that hand. -/
def Instruction.discardOne (who : SinglePlayer slots) (chooser : Option (SinglePlayer slots) := none) : Instruction slots :=
  .withSelection (.cardsIn .hand who) (.chooseOne (chooser.getD who)) (.discardCard (.onlyMember .boundObjects))

/-- CR 701.6a, 614.15, 603.10e. A resolving counter effect can replace
its own graveyard instruction. Change zones once, using the selected destination,
then observe the counter with the spell and abilities from before that move. -/
def counterSpell? [DecidableEq α] (s : State α) (r : Ref) (book : Rulebook α)
    (destination : MoveDestination := .ownersGraveyard) (cause : Option (StackObject α) := none) : Option (State α) := do
  let before := s.board
  let spell ← before.lookup r
  guard (spell.zone == .stack && !spell.protectsSpell book .counterSelf)
  let moved := s.moveToTop r destination.place (before := some before)
  let arrived ← moved.cards[r.slot]?
  guard (arrived.generation != r.generation)
  let origin := cause.map fun item => match item with
    | .spell o => (StackObject.spell ((item.currentOrLastSource? s).getD o)).spellOrAbilityInfo
    | .ability _ => item.spellOrAbilityInfo
  let sources := spell :: (cause.bind fun item => match item with
    | .spell _ => item.currentOrLastSource? s
    | .ability _ => none).toList
  let fact : CounteredSpell := ⟨r, spell.controllerOrOwner, (StackObject.spell spell).targets,
    arrived.place.zone arrived.owner, origin⟩
  let next := if cause.any (·.id == .spell r) then moved else moved.endDurations (.spell r)
  let countered := recordEventOn book before next (.spellCountered fact) sources
  return recordZoneChanges book before countered [r]

def counterSpell [DecidableEq α] (s : State α) (r : Ref) (book : Rulebook α := .empty)
    (destination : MoveDestination := .ownersGraveyard) (cause : Option (StackObject α) := none) : State α :=
  (counterSpell? s r book destination cause).getD s

/-- CR 614.7. A self-replacing destination cannot move an uncounterable
spell or generate a counter event, whatever the requested destination. -/
theorem counterSpell_protected [DecidableEq α] (s : State α) (r : Ref) (book : Rulebook α)
    (destination : MoveDestination) (cause : Option (StackObject α)) (spell : Object α)
    (found : s.board.lookup r = some spell) (protected_ : spell.protectsSpell book .counterSelf = true) :
    counterSpell s r book destination cause = s := by
  simp [counterSpell, counterSpell?, found, protected_, guard, failure]

/-- CR 113.9 and 701.6a. Removing an ability by stack identity preserves
its source, other activations, and resources already paid for it. -/
def counterStackObject [DecidableEq α] (book : Rulebook α) (s : State α) (item : StackId)
    (destination : MoveDestination := .ownersGraveyard) (cause : Option (StackObject α) := none) : State α :=
  match item with
  | .spell r => counterSpell s r book destination cause
  | .ability id =>
    if s.stackAbilities.any (·.ability.id == id) then
      let next := if cause.any (·.id == .ability id) then s else s.endDurations (.ability id)
      ({next with stackAbilities := s.stackAbilities.filter (·.ability.id != id)} : State α).observeStateTriggers book
    else s

/-- CR 701.26a/b. Only a live permanent with the opposite status can change.
Read the simultaneous selection from one board, even for repeated references. -/
def Board.changingTapStatus (board : Board α) (refs : List Ref) (tapped : Bool) : Board α :=
  board.filter fun o => refs.contains o.ref && o.zone == .battlefield && o.card.tapped != tapped

theorem Board.mem_changingTapStatus_iff (board : Board α) (refs : List Ref) (tapped : Bool) (o : Object α) :
    o ∈ board.changingTapStatus refs tapped ↔
      o ∈ board ∧ o.ref ∈ refs ∧ o.zone = .battlefield ∧ o.card.tapped ≠ tapped := by
  simp [changingTapStatus, Bool.and_eq_true, and_assoc]

def State.tapObjects [DecidableEq α] (s : State α) (refs : List Ref) (book : Rulebook α := .empty)
    (forSpell : Option SpellTapCause := none) : State α :=
  let selected := s.board.changingTapStatus refs true
  let tapped := selected.foldl (fun st o => st.edit o.ref fun c => {c with tapped := true}) s
  recordTaps book s tapped (selected.map Object.ref) forSpell

/-- CR 701.26b. Select each actual tapped permanent on the same board,
even when the instruction mentions it more than once. -/
def Board.toUntap (board : Board α) (refs : List Ref) : Board α :=
  board.changingTapStatus refs false

theorem Board.mem_toUntap_iff (board : Board α) (refs : List Ref) (o : Object α) :
    o ∈ board.toUntap refs ↔ o ∈ board ∧ o.ref ∈ refs ∧ o.zone = .battlefield ∧ o.card.tapped = true := by
  simp [toUntap, mem_changingTapStatus_iff]

/-- An untap attempt on a tapped permanent consumes one stun counter.
Only permanents that became untapped generate an untap event. -/
def untapObjects [DecidableEq α] (book : Rulebook α) (s : State α) (refs : List Ref) : State α := Id.run do
  let before := s.board
  let tapped := before.toUntap refs
  let (stunned,ready) := tapped.partition (·.card.counters.contains .stun)
  let after := ready.foldl (fun st o => st.edit o.ref fun c => {c with tapped := false}) s
  let removed := changeCounterBatch book before after (stunned.map fun o => ⟨.object o.ref,.stun,-1,none,false⟩)
  if ready.isEmpty then return removed
  let current := s.observeControlAfterStatusChange removed.expireDurations
  return recordEventBatchOn book current.board current (ready.map fun o => .untapped o.ref)

end Qedh
