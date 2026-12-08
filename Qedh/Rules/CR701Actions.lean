import Qedh.Rules.CR603Events
import Qedh.Rules.CR405Stack
import Qedh.Rules.CR102Players

namespace Qedh

/-- CR 701.21a. Only the specified player's current permanents can be sacrificed. -/
def sacrificable (before : Board α) (p : Player) (refs : List Ref) : List Ref :=
  refs.eraseDups.filter fun r => (before.lookup r).any fun o => o.zone == .battlefield && o.values.controller == some p

theorem mem_sacrificable_iff (before : Board α) (p : Player) (refs : List Ref) (r : Ref) :
    r ∈ sacrificable before p refs ↔ r ∈ refs ∧
      (before.lookup r).any (fun o => o.zone == .battlefield && o.values.controller == some p) = true := by
  simp [sacrificable, mem_eraseDups]

/-- Use one pre-event battlefield for every member of the batch. The owner's
top-first order changes graveyard positions independently of event identity. -/
def sacrificePermanents [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player) (refs : List Ref)
    (topFirst : List Ref := []) : State α :=
  let before := s.board
  let leaving := sacrificable before p refs
  let chosen := topFirst.eraseDups.filter leaving.contains
  let order := leaving.filter (!chosen.contains ·) ++ chosen.reverse
  let moved := order.foldl (fun st r => st.moveToTop r .graveyard (before := some before)) s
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
  let orders := (duelSeating.apnap s.active).filterMap fun owner =>
    let cards := leaving.filter fun r => (board.lookup r).any fun o =>
      o.card.owner == owner && o.card.kind == .card && o.card.counterDestination .graveyard == .graveyard
    if cards.length ≥ 2 then some (owner, cards) else none
  continueSacrifice book s origin p leaving [] orders

/-- CR 701.9a. Discarding moves the card from its owner's hand to that
player's graveyard. Other moves to a graveyard can have different causes. -/
def State.discardCard (s : State α) (r : Ref) : State α := Id.run do
  let some c := s.cards[r.slot]? | return s
  if c.kind != .card || c.place.zone c.owner != .hand c.owner then return s
  return s.moveToTop r .graveyard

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
  return recordEventOn book before next (.spellCountered fact) sources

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
      {next with stackAbilities := s.stackAbilities.filter (·.ability.id != id)}
    else s

/-- CR 701.8. Destruction respects indestructible. Death triggers observe
the source and other permanents before the move. -/
def destroyPermanent [DecidableEq α] (book : Rulebook α) (s : State α) (r : Ref) : State α := Id.run do
  let b := s.board
  let some o := b.lookup r | return s
  if o.zone != .battlefield || o.values.face.keywords.contains .indestructible then return s
  if o.card.counters.contains .shield then
    return changeCounterBatch book b s [⟨.object r,.shield,-1,none,false⟩]
  return recordDeparture book b (s.moveToTop r .graveyard) r

/-- An untap attempt on a tapped permanent consumes one stun counter.
Only permanents that became untapped generate an untap event. -/
def untapObjects [DecidableEq α] (book : Rulebook α) (s : State α) (refs : List Ref) : State α := Id.run do
  let before := s.board
  let tapped := before.filter fun o => refs.contains o.ref && o.zone == .battlefield && o.card.tapped
  let (stunned,ready) := tapped.partition (·.card.counters.contains .stun)
  let after := ready.foldl (fun st o => st.edit o.ref fun c => {c with tapped := false}) s
  let removed := changeCounterBatch book before after (stunned.map fun o => ⟨.object o.ref,.stun,-1,none,false⟩)
  let board := removed.board
  return recordEventBatchOn book board removed (ready.map fun o => .untapped o.ref)

/-- CR 701.17 and 404.3. Multiple cards entering the graveyard together
require their owner's ordering. Later instructions wait for that choice. -/
def mill (origin : StackObject α) (n : Nat) (st : State α) (p : Player) : State α := Id.run do
  if let some prompt := st.resolutionPrompt then
    let task := BoundInstruction.mk [.player] (.millCards (.target (.atIndex 0)) n) ⟨[.single (some (.player p))], rfl⟩ none
    return { st with resolutionPrompt := some { prompt with remaining := prompt.remaining ++ [task] } }
  let refs := ((st.baseBoard.inZone (.library p)).take n).map Object.ref
  match refs with
  | [] => return st
  | [r] => return st.moveToTop r .graveyard
  | _ => return { st with resolutionPrompt := some ⟨p, .graveyardOrder refs, origin, []⟩ }

end Qedh
