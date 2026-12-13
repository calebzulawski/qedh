import Qedh.Play
import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Rooms
open Cards

private def r (slot : Nat) : Ref := ⟨slot, 0⟩
private def roomType := Subtype.classified .enchantment "Room"
private def left : Face Text := {
  name := "Entry Hall"
  types := [.enchantment]
  subtypes := [roomType]
  cost := some {exact := [.colored .red]}
  abilities := [.text (.triggered (.doorUnlocked .left) {instructions := [.changeLife .controller 1]})] }
private def right : Face Text := {
  name := "Workshop"
  types := []
  cost := some {generic := 1, exact := [.colored .blue]}
  abilities := [.text (.triggered (.doorUnlocked .right) {instructions := [.changeLife .controller 2]})] }
private def printing : OracleCardFaces Text := ⟨.split, left, right⟩
private def roomsBook := {book with oracleCards := [], oracleCardFaces := [printing]}
private def room (place : Place := .battlefield .one) : Card Text :=
  {printed := left, splitRight := some right, owner := .one, place}
private def passes : List Move := [.act .one .pass, .act .two .pass]
private def stock : List Mana := [.colorless, .colored .red, .colored .blue]
private def hand : State Text := {cards := [room .hand], mana := ⟨stock, []⟩}
private def rightOnly : UnlockedDoors := {right := true}
private def both : UnlockedDoors := ⟨true, true⟩
private def watcher : Card Text := {
  printed := {forest with abilities := [
    .text (.triggered (.enters (.subtype roomType)) {}),
    .text (.triggered (.roomFullyUnlocked .controller) {}),
    .text (.staticRules {additionalTriggers := [{cause := some (.enters (.subtype roomType))}]})]}
  owner := .one
  place := .battlefield .one }

private def castRight (s : State Text) : Option (State Text) :=
  Play.prepareCast? roomsBook s .one (r 0) (face := .split .right) >>= play? roomsBook s

set_option maxRecDepth 6500 in
/-- CR 709.5a–e. Both doors share the printed type line. Only the cast
door is visible on the stack and unlocked as the enchantment enters. -/
theorem cast_enters_unlocked : (do
    let s := {hand with cards := [room .hand, watcher]}
    let card ← s.board.lookup (r 0)
    guard (card.manaValue == 3 && card.values.face.rulesNames == ["Entry Hall", "Workshop"] &&
      roomsBook.resolveName? (.hasSubtype roomType) "Workshop" == some "Workshop" &&
      !canProposeCast roomsBook s .one (r 0) [] (face := .split .fused))
    let cast ← castRight s
    let spell ← cast.board.lookup (r 0).next
    guard (spell.zone == .stack && spell.manaValue == 2 && spell.values.room.isSome &&
      spell.values.face.types == [.enchantment] && spell.values.face.subtypes == [roomType] &&
      spell.values.face.rulesNames == ["Workshop"] && cast.mana.one == [.colored .red])
    let entered ← replay roomsBook cast passes
    let permanent ← entered.board.lookup spell.ref.next
    let unlocks := entered.waiting.filter fun a => match a.origin with
      | .trigger (.doorUnlocked .right) (.roomDoorsChanged event) _ =>
        event.room == permanent.ref && event.before == {} && event.after == rightOnly
      | _ => false
    let enters := entered.waiting.filter fun a => match a.origin with
      | .trigger (.enters _) (.enteredBattlefield _) _ => true
      | _ => false
    return permanent.zone == .battlefield && permanent.manaValue == 2 &&
      permanent.card.unlockedDoors == rightOnly && permanent.values.face.rulesNames == ["Workshop"] &&
      permanent.values.face.abilities == right.abilities && unlocks.length == 1 && enters.length == 2) =
      some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 116.2m, 709.5e. Unlocking pays the locked cost at sorcery timing
and establishes the designation without a stack entry. -/
theorem pay_to_unlock : (do
    let ready : State Text := {cards := [{room with unlockedDoors := rightOnly}, watcher], mana := ⟨[.colored .red], []⟩}
    let action := SpecialAction.unlockDoor (r 0) .left
    let prepare := fun s => Play.prepareSpecialMove? roomsBook s .one action
    guard ((prepare {ready with step := .upkeep}).isNone &&
      (prepare {ready with active := .two}).isNone &&
      (prepare {ready with cards := [room (.battlefield .two), watcher]}).isNone &&
      (prepare {ready with cards := ready.cards ++ [room (.stack .one)]}).isNone &&
      (prepare {ready with mana := .both []}).isNone &&
      !isLegal roomsBook ready .one (.special (.unlockDoor (r 0) .right)))
    let move ← prepare ready
    let st ← play? roomsBook ready move
    let o ← st.board.lookup (r 0)
    return st.stack.isEmpty && st.window == .priority .one && st.mana.one.isEmpty &&
      o.card.unlockedDoors == both && o.manaValue == 3 &&
      st.waiting.map (fun a => a.source) == [r 0, r 1]) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 709.5b, 707.10. A spell copy carries its cast door into entry.
A new token copying a permanent has both doors but starts locked. -/
theorem copy_spell_and_permanent : (do
    let spell ← castRight hand
    let copied ← copyStackSpell? roomsBook spell (r 0).next .one
    let spellCopy ← copied.board.lookup (r 1)
    guard (spellCopy.values.room.isSome && spellCopy.values.face.rulesNames == ["Workshop"] &&
      spellCopy.card.splitCast == some .right)
    let entered ← replay roomsBook copied passes
    let token ← entered.board.lookup (r 1).next
    guard (token.card.kind == .token && token.card.unlockedDoors == rightOnly &&
      token.values.face.rulesNames == ["Workshop"])
    let doubled := createTokenCopies roomsBook entered [.one] token.ref 1
    let newToken ← doubled.board.lookup (r 2)
    return newToken.card.kind == .token && newToken.values.room.isSome &&
      newToken.card.unlockedDoors == {} && newToken.values.face.rulesNames.isEmpty &&
      newToken.values.face.abilities.isEmpty && newToken.manaValue == 0 &&
      newToken.values.face.subtypes == [roomType] && doubled.waiting == entered.waiting) =
    some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 709.3c. A copy of the card retains the choice of either door at the
point when the resolving instruction grants permission to cast it. -/
theorem cast_room_card_copy : (do
    let body := AbilityBody.withTarget (.object (.inZone .exile)) fun t =>
      [.offerCastCardCopy .controller t .withoutManaCost]
    let spell : Card Text := {
      printed := {name := "Borrow a room", types := [.instant], abilities := [.text (.spell body)]}
      owner := .one
      place := .stack .one [.object (r 1)] }
    let offered ← replay roomsBook {cards := [spell, room .exile]} passes
    guard (Play.decision offered == .castCardCopy .one (r 2) .withoutManaCost [.split .left, .split .right])
    let cast ← play? roomsBook offered (.castCardCopy .one (some []) (face := some (.split .left)))
    let copy ← cast.board.lookup (r 2).next
    guard (copy.card.kind == .cardCopy && copy.values.face.rulesNames == ["Entry Hall"] && copy.values.room.isSome)
    let after ← replay roomsBook cast passes
    let token ← after.board.lookup copy.ref.next
    return token.card.kind == .token && token.card.unlockedDoors == {left := true} &&
      token.values.face.rulesNames == ["Entry Hall"]) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 709.5. A copy effect uses the recipient's door designations.
Moving a physical Room without casting it creates a fresh, locked permanent. -/
theorem copy_uses_recipients_designations : (do
    let source := {room with unlockedDoors := both}
    let recipient := {room with unlockedDoors := rightOnly}
    let start : State Text := {cards := [source, recipient]}
    let values ← start.copiableValues? (r 0)
    let doors ← values.room
    let effect : Effect Text := {layer := .copy, timestamp := 1, selector := .ref (r 1), change := .copyRoom doors}
    let copied := {start with effects := [effect]}
    let live ← copied.board.lookup (r 1)
    guard (live.values.face.rulesNames == ["Workshop"] && live.card.unlockedDoors == rightOnly)
    let away := copied.moveToTop (r 1) .exile
    let exile ← away.board.lookup (r 1).next
    let returned ← enterBattlefield? roomsBook away exile.ref .one
    let reentered ← returned.board.lookup exile.ref.next
    return exile.values.face.rulesNames == ["Entry Hall", "Workshop"] && reentered.values.face.rulesNames.isEmpty &&
      reentered.card.unlockedDoors == {} && reentered.values.face.types == [.enchantment] &&
      reentered.values.face.subtypes == [roomType]) = some true := by decide +kernel

private def offerDoor (change : DoorChange) (designations : UnlockedDoors) : Option (State Text) := do
  let effect : AbilityBody := AbilityBody.withTarget (.object (.subtype roomType)) fun t =>
    [.changeRoomDoor .controller (.object t) change, .changeLife .controller 4]
  let spell : Card Text := {
    printed := {name := "Door instruction", types := [.instant], abilities := [.text (.spell effect)]}
    owner := .one
    place := .stack .one [.object (r 1)] }
  replay roomsBook {cards := [spell, {room with unlockedDoors := designations}]} passes

set_option maxRecDepth 6500 in
/-- CR 709.5f–g. A resolving instruction uses the eligible doors of the
same live permanent and resumes its remaining text after the typed reply. -/
theorem resolution_chooses_doors : (do
    let answer := fun door => Move.answer (some .one) (.chooseDoor door)
    let opening ← offerDoor .unlock {}
    guard (Play.decision opening == .resolution (some .one) (.chooseDoor [.left, .right]) &&
      (play? roomsBook opening (.answer (some .two) (.chooseDoor .right))).isNone)
    let opened ← play? roomsBook opening (answer .right)
    let locking ← offerDoor .lock both
    guard (Play.decision locking == .resolution (some .one) (.chooseDoor [.left, .right]))
    let closed ← play? roomsBook locking (answer .left)
    let forced ← offerDoor .unlock rightOnly
    let noChange ← offerDoor .unlock both
    let designations := fun (s : State Text) => (s.board.lookup (r 1)).map (·.card.unlockedDoors)
    return [opened, closed, forced, noChange].all (fun s => s.life.one == 24 && s.resolutionPrompt.isNone) &&
      [opened, closed, forced, noChange].map designations ==
        [some rightOnly, some rightOnly, some both, some both]) = some true := by decide +kernel

/-- CR 709.5h–i. Both doors and the fully-unlocked condition see one
transition, with a distinct trigger for each matching printed ability. -/
theorem unlock_both_in_one_event : (do
    let s : State Text := {cards := [room, watcher]}
    let unlocked ← s.setRoomDoors? roomsBook .one (r 0) both
    let occurrences := unlocked.waiting.filterMap fun a => match a.origin with
      | .trigger trigger (.roomDoorsChanged delta) _ =>
        if delta.before == {} && delta.after == both then some trigger else none
      | _ => none
    return occurrences) = some [.doorUnlocked .left, .doorUnlocked .right, .roomFullyUnlocked .controller] := by decide +kernel

#guard (offerDoor .unlock {}).any fun s => (XMage.roundTripState s).toOption == some s

end Qedh.Tests.Rooms
