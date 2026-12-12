import QedhTests.XMage

namespace Qedh.Tests.ObjectReferences
open Cards

private def ref (slot generation : Nat) : Ref := ⟨slot,generation⟩
private def passes : List Move := [.act .one .pass, .act .two .pass]
private def card (face : Face Text) (owner : Player) (place : Place) : Card Text :=
  {printed := face, owner, place}

/-- CR 608.2m. A spell can move itself off the stack, suspend for a payment
and finish its instructions. The final zone change uses the original identity. -/
theorem finish_departed_spell : (do
    let op : Instruction [] := .withResult (.exile .source) .nothing
    let offer : Instruction [] := .ifPaysCost .controller .optional (.resources {life := 1})
      (.givePlayerCounters .controller .energy 1) .nothing
    let face : Face Text := {name := "Resolution witness", types := [.instant], abilities := [
      .text (.spell {instructions := [op, offer, .givePlayerCounters .controller .ticket 1]})]}
    let s : State Text := {cards := [card face .two (.stack .one)]}
    let pending ← replay book s passes
    guard (pending.stack.isEmpty && pending.resolutionPrompt.isSome && pending.playerCounters.one.isEmpty)
    let done ← play? book pending (.answerCost .one (some {}))
    return (done.board.lookup (ref 0 1)).any (·.zone == .exile) && done.life.one == 19 &&
      done.resolutionPrompt.isNone && done.playerCounters.one.contains .energy &&
      done.playerCounters.one.contains .ticket) = some true := by decide

private def blinkStart (spell := cloudshift) : State Text := {
  cards := [{card grizzlyBears .two (.battlefield .one) with counters := [.plusOne]},
    card spell .one .hand, card grizzlyBears .two (.battlefield .two)]
  mana := ⟨[.colored .white],[]⟩ }
private def castBlink (r : Ref) : Move :=
  .act .one (.cast (ref 1 0) [.object r]) {spent := [.colored .white]}

/-- A stolen creature returns under the caster's control as a fresh object. Losing
its counter distinguishes returning the card from simply keeping the original. -/
theorem cloudshift_returns_new_object : (do
    let s := blinkStart
    guard ((play? book s (castBlink (ref 2 0))).isNone)
    let done ← replay book s (castBlink (ref 0 0) :: passes)
    guard ((done.board.lookup (ref 0 0)).isNone && (done.board.lookup (ref 0 1)).isNone)
    let bears ← done.board.lookup (ref 0 2)
    return (bears.card.owner,bears.card.place,bears.card.counters)) =
      some (.two,.battlefield .one,[]) := by decide +kernel

/-- Both names are in scope after exile. An instruction using the original target
cannot leave a continuous effect on either the departed or the returned generation. -/
theorem stale_target_gets_no_modifier : (do
    let body := AbilityBody.withTarget creatureSlot fun t => [.bindObject (.exile (.object t)) fun moved =>
      .sequence (.untilEndOfTurn (.target t.weaken) (.stats ⟨3,3⟩)) (.putOnBattlefield moved .controller)]
    let s := blinkStart {cloudshift with abilities := [.text (.spell body)]}
    let done ← replay book s (castBlink (ref 0 0) :: passes)
    let returned ← done.board.lookup (ref 0 2)
    return (done.effects.isEmpty, returned.powerToughness)) = some (true, some ⟨2,2⟩) := by decide +kernel

private def waitingBlink : Face Text := {cloudshift with abilities := [.text (.spell
  (AbilityBody.withTarget creatureSlot fun t => [.bindObject (.exile (.object t)) fun exiled =>
    .sequence (.addManaSymbol .controller (some (.hybrid (.generic 2) (.unit (.colored .blue)))))
      (.putOnBattlefield exiled .controller)]))]}

/- A prompt saves both the new local and the original target. Loading and completing
the saved resolution performs the return on the same generation. -/
#guard (do
  let paused ← replay book (blinkStart waitingBlink) (castBlink (ref 0 0) :: passes)
  let prompt ← paused.resolutionPrompt
  guard (prompt.remaining.map (·.targets.values) ==
    [[.result (some (ref 0 1)), .single (some (.object (ref 0 0)))]])
  let loaded ← (XMage.decodeState (Lean.toJson paused)).toOption
  guard (loaded == paused)
  let done ← play? book loaded (.chooseMana .one [.colored .blue])
  return ((done.board.lookup (ref 0 2)).map Object.zone, done.stack.isEmpty)) == some (some .battlefield, true)

private def moveSpell (destination : MoveDestination) : Face Text := {cloudshift with abilities := [.text (.spell
  (AbilityBody.withTarget creatureSlot fun t => [.bindObject (.move (.object t) destination) fun moved =>
    .sequence (.putOnBattlefield moved .controller) (.changeLife .controller 1)]))]}

/-- Finality redirects the move to exile. The same continuation follows the actual
public move, or receives no object for the hand and still executes the life change. -/
theorem public_and_hidden_destinations : (do
    let run := fun dest => Id.run do
      let start := blinkStart (moveSpell dest)
      let s := start.edit (ref 0 0) (fun c => {c with counters := [.finality]})
      return (replay book s (castBlink (ref 0 0) :: passes)).bind fun done =>
        done.cards[0]?.map fun c => (c.place,c.generation,done.life.one)
    return (← run .ownersGraveyard, ← run .ownersHand)) =
      some ((.battlefield .one,2,21),(.hand,1,21)) := by decide +kernel

private def entryObserver : Face Text := {name := "Entry observer", types := [.artifact], abilities := [
  .text (.triggered (.enters (.hasType .creature)) {instructions := [.putCounters (.one .eventSubject) .plusOne 1]})]}

/-- The same event operand can name a live entrant for an action, without adding
a target to the trigger or using the observing artifact as its recipient. -/
theorem counter_on_entering_object : (do
    let start := blinkStart
    let s := {start with cards := start.cards ++ [card entryObserver .one (.battlefield .one)]}
    let returned ← replay book s (castBlink (ref 0 0) :: passes)
    let done ← replay book returned (.stackTriggers .one [.plain 0 []] :: passes)
    return ((← done.cards[0]?).counters,(← done.cards[3]?).counters)) = some ([.plusOne],[]) := by decide +kernel

/-- CR 608.2k. The trigger's event matched a creature. Its effect acts on
that generation after an activation has removed the creature card type. -/
theorem trigger_subject_changes_type : (do
    let face := {grizzlyBears with types := [.artifact, .creature], abilities := [
      .text (.activated {} {instructions := [.untilEndOfTurn .source (.typeLine [.removeTypes [.creature]])]})]}
    let s : State Text := {cards := [card entryObserver .one (.battlefield .one), card face .one (.stack .one)]}
    let entered ← replay book s passes
    let waiting ← play? book entered (.stackTriggers .one [.plain 0 []])
    let changed ← replay book waiting (.act .one (.activate (ref 1 1) 0 []) :: passes)
    let object ← changed.board.lookup (ref 1 1)
    guard (!object.values.face.types.contains .creature && object.card.counters.isEmpty)
    let done ← replay book changed passes
    return (done.board.lookup object.ref).any fun o => o.card.counters == [.plusOne]) = some true := by decide +kernel

private def readSpell : Ability Text := .text (.triggered (.casts .everyone .any)
  {instructions := [.adjustLife .controller .gain (.objectQuantity .eventSubject .manaValue)]})

-- A saved trigger keeps its clause on the stack. Earlier snapshots only
-- stored the event and body and must still decode as unconditional.
#guard (do
  let event := Trigger.begins .controller (.step .upkeep)
  let condition : RuleCondition [] := .both (.matches .source (.hasType .artifact))
    (.atLeast (.lifeTotal .controller) (.constant 20))
  let body : AbilityBody := {instructions := [.givePlayerCounters .controller .energy 1]}
  let face : Face Text := {
    name := "Observer"
    types := [.artifact]
    abilities := [.text (.triggered event body (some condition))] }
  let before := beginUpkeep book ({cards := [card face .one (.battlefield .one)]} : State Text)
  let stacked ← play? book before (.stackTriggers .one [.plain 0 []])
  let loaded ← (XMage.roundTripState stacked).toOption
  let entry ← loaded.stackAbilities.head?
  let legacy := Lean.Json.mkObj [("triggered", Lean.Json.mkObj [
    ("condition", Lean.toJson event), ("body", Lean.toJson body)])]
  let oldText ← (Lean.fromJson? (α := AbilityText) legacy).toOption
  let oldOrigin := Lean.Json.mkObj [("trigger", Lean.Json.mkObj [
    ("condition", Lean.toJson event), ("event", Lean.toJson (GameEvent.stepBegan .one .upkeep))])]
  let old ← (Lean.fromJson? (α := AbilityOrigin Text) oldOrigin).toOption
  let gone := loaded.moveToTop (ref 0 0) .exile
  let done ← replay book gone passes
  return loaded == stacked && entry.ability.origin.interveningIf? == some condition &&
    done.stack.isEmpty && done.playerCounters.one.isEmpty && oldText == .triggered event body &&
    old == .trigger event (.stepBegan .one .upkeep)) == some true
private def counterSpellTrigger : Ability Text := .text (.triggered (.casts .everyone .any)
  {instructions := [.counterSpellObject .eventSubject]})
private def watcher : Face Text :=
  {name := "Cast observer", types := [.artifact], abilities := [readSpell, counterSpellTrigger]}

private def triggerOrder (first second : Nat) : Option (Int × Place) := do
  let s : State Text := {
    cards := [card watcher .one (.battlefield .one), card alphaMyr .one .hand]
    mana := ⟨[.colorless,.colorless],[]⟩}
  let done ← replay book s ([.act .one (.cast (ref 1 0) []) {spent := [.colorless,.colorless]},
    .stackTriggers .one [.plain first [],.plain second []]] ++ passes ++ passes)
  return (done.life.one, (← done.cards[1]?).place)

/-- The spell has mana value two. The reading trigger observes that value on
the stack or at departure, whichever resolution order the player chose. -/
theorem spell_value_in_both_orders :
    triggerOrder 0 1 = some (22,.graveyard) ∧ triggerOrder 1 0 = some (22,.graveyard) := by decide +kernel

-- Legacy stack snapshots contained a single optional source. Preserve its
-- generation and characteristics when loading the new, shared snapshot table.
#guard (do
  let o := (card grizzlyBears .one (.battlefield .one)).baseObject 0
  let a : AbilityInstance Text := {
    id := 1, source := o.ref, index := 0, key := none
    controller := .one, origin := .activation {}, program := .fixed {}}
  let fields ← (Lean.toJson a).getObj?.toOption
  let old := (Lean.Json.obj (fields.erase "lastKnown")).setObjVal! "lastKnownSource" (Lean.toJson o)
  let loaded ← (Lean.fromJson? (α := AbilityInstance Text) old).toOption
  return loaded.lastKnownSource == some o && loaded.lastKnown == [o]) == some true

-- The original instruction JSON predates counters on the entering object.
#guard (do
  let op : Instruction [] := .putOnBattlefield .source .controller
  let json := Lean.toJson op
  let fields ← ((← (json.getObjVal? "putOnBattlefield").toOption).getObj?).toOption
  let legacy := json.setObjVal! "putOnBattlefield" (.obj (fields.erase "counters"))
  return (← (Lean.fromJson? (α := Instruction []) legacy).toOption) == op) == some true

end Qedh.Tests.ObjectReferences
