import Qedh.Play
import QedhTests.XMage.Snapshot

namespace Qedh.Tests.InsetSpells
open Cards

private def r (slot : Nat) : Ref := ⟨slot, 0⟩
private def passes (p : Player := .one) : List Move := [.act p .pass, .act p.opponent .pass]
private def normal : Face Text := {grizzlyBears with name := "Guide", cost := some {generic := 2}}
private def inset (kind : InsetKind) (body : AbilityBody) (cost : PrintedManaCost := {}) : InsetFace Text :=
  ⟨kind, {name := "Detour", types := [.instant], cost := some cost, abilities := [.text (.spell body)]}⟩
private def detour := inset .adventure {instructions := [.changeLife .controller 1]} {exact := [.colored .red]}
private def guide (place : Place) (owner := Player.one) : Card Text :=
  {printed := normal, inset := some detour, owner, place}
private def stock : List Mana := [.colored .red, .colorless, .colorless]
private def catalog : Rulebook Text :=
  {book with oracleCardFaces := [⟨.adventure, normal, detour.face⟩]}

set_option maxRecDepth 6500 in
/-- CR 601.3e, 716.2–4. Register the inset once and use its own timing,
types, color and price while casting. Resolve back to the normal face in exile. -/
theorem adventure_cast_and_return : (do
    let initial : State Text := {
      cards := [catalog.withInset {printed := normal, owner := .one, place := .hand}]
      mana := ⟨stock, []⟩
      step := .upkeep }
    let card ← initial.board.lookup (r 0)
    guard (card.values.face.rulesNames == ["Guide"] && card.values.face.types == [.creature] &&
      (ObjectFilter.hasInset .adventure).matches initial.board card &&
      !isLegal catalog initial .one (.cast (r 0) [] (face := .front)))
    let move ← Play.prepareCast? catalog initial .one (r 0) (face := .inset .adventure)
    let cast ← play? catalog initial move
    let spell ← cast.board.lookup (r 0).next
    guard (spell.values.face.rulesNames == ["Detour"] && spell.values.face.types == [.instant] &&
      spell.values.face.colors == [.red] && spell.manaValue == 1 &&
      (ObjectFilter.castAsInset .adventure).matches cast.board spell &&
      !(ObjectFilter.hasInset .adventure).matches cast.board spell && cast.mana.one == [.colorless, .colorless])
    let copies ← copyStackSpell? catalog cast spell.ref .one
    let copy ← copies.board.lookup (r 1)
    guard (copy.card.castInset == some .adventure && copy.values.inset.isNone &&
      copy.values.face == spell.values.face)
    let copiedResolution ← replay catalog copies (passes .one)
    guard ((copiedResolution.board.lookup copy.ref.next).any (fun o =>
      o.zone == .exile && o.card.adventuredFor.isNone) && (pending copiedResolution).contains (.ceaseCopy copy.ref.next))
    let resolved ← replay catalog cast (passes .one)
    let exiled ← resolved.board.lookup spell.ref.next
    let main := {resolved with step := .precombatMain}
    guard (exiled.zone == .exile && exiled.values.face.rulesNames == ["Guide"] && exiled.card.adventuredFor == some .one &&
      resolved.life.one == 21 && !canProposeCast catalog main .one exiled.ref [] (face := .inset .adventure))
    let move ← Play.prepareCast? catalog main .one exiled.ref
    let normalCast ← play? catalog main move
    let newSpell ← normalCast.board.lookup exiled.ref.next
    return newSpell.values.face.rulesNames == ["Guide"] && newSpell.card.adventuredFor.isNone &&
      newSpell.card.castInset.isNone && newSpell.values.inset == some detour) = some true := by decide +kernel

private def castOffer (price : CastPrice) (mode : CardPlayMode) : Instruction [] :=
  .offerCardPlay .controller (.specific (r 1)) mode price
private def offerFromExile (place : Card Text) (mode : CardPlayMode) : Option (State Text) := do
  let spell : Card Text := {
    printed := {detour.face with name := "Open offer", abilities := [
      .text (.spell {instructions := [castOffer .withoutManaCost mode]})]}
    owner := .one
    place := .stack .one}
  replay book {cards := [spell, place]} (passes .one)

set_option maxRecDepth 6500 in
/-- CR 716.3d, 305.3. The resolver can play the land from the other
player's exile. An independent play effect can also offer land or Adventure. -/
theorem adventure_land_choices : (do
    let land := {guide .exile .two with printed := forest}
    let offered ← offerFromExile land .play
    guard (Play.decision offered == .castOfferedCard .one (r 1) .exile (.inset .adventure) .withoutManaCost
      (landOption := true))
    let played ← play? book offered (.chooseLandPlay .one true)
    guard (played.landsPlayed.one == 1 && played.stack.isEmpty &&
      (played.board.lookup (r 1).next).any (fun o => o.zone == .battlefield && o.values.controller == some .one))
    let cast ← play? book offered (.castOfferedCard .one (some []))
    let resolved ← replay book cast (passes .one)
    let id := (r 1).next.next
    guard ((resolved.board.lookup id).any (fun o => o.zone == .exile && o.card.owner == .two &&
      o.card.adventuredFor == some .one) &&
      !isLegal book {resolved with active := .two, window := .priority .two} .two (.playLand id))
    let playedAfter ← play? book resolved (.act .one (.playLand id))
    return playedAfter.landsPlayed.one == 1 && (playedAfter.board.lookup id.next).any (·.card.adventuredFor.isNone)) =
      some true := by decide +kernel

private def drawnLand : Card Text := {printed := forest, owner := .one, place := .library}
private def omenBoard : State Text := {cards := [
  {guide .hand with inset := some (inset .omen {instructions := [.changeLife .controller 2]})}, drawnLand]}
private def omenPrompt : Option (State Text) := do
  let watcher : Card Text := {
    printed := {forest with abilities := [.text (.triggered (.shuffles .controller) {})]}
    owner := .one
    place := .battlefield .one}
  let before := {omenBoard with cards := omenBoard.cards ++ [watcher]}
  let cast ← play? book before (.act .one (.cast (r 0) [] (face := .inset .omen)))
  replay book cast (passes .one)

set_option maxRecDepth 6500 in
/-- CR 721.3d. Successful resolution moves the card into its owner's library
and suspends for a valid shuffle outcome before reporting completion. -/
theorem omen_shuffles_once : (do
    let prompt ← omenPrompt
    let arrival := (r 0).next.next
    guard (Play.decision prompt == .resolution none (.shuffleOutcome .one) && prompt.life.one == 22 &&
      (prompt.board.lookup arrival).any (fun o => o.zone == .library .one && o.values.face.rulesNames == ["Guide"] &&
        (ObjectFilter.hasInset .omen).matches prompt.board o) &&
      (play? book prompt (.shuffleOutcome [r 1, r 0])).isNone)
    let done ← play? book prompt (.shuffleOutcome [r 1, arrival])
    return done.library .one == [r 1, arrival] && done.resolutionPrompt.isNone && done.life.one == 22 &&
      done.window == .priority .one && done.waiting.map (·.source) == [r 2]) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 716.3c, 721.3c–d. Copies keep their inset spell identity. A countered
Omen stays in the graveyard, while a resolved copy shuffles before it ceases. -/
theorem omen_copy_and_counter : (do
    let cast ← play? book omenBoard (.act .one (.cast (r 0) [] (face := .inset .omen)))
    let original := (r 0).next
    let countered ← counterSpell? cast original book
    guard ((countered.board.lookup original.next).any (·.zone == .graveyard .one) && countered.resolutionPrompt.isNone)
    let copied ← copyStackSpell? book cast original .one
    let copy ← copied.board.lookup (r 2)
    guard (copy.values.face.rulesNames == ["Detour"] && copy.card.castInset == some .omen && copy.card.inset.isNone)
    let prompt ← replay book copied (passes .one)
    let done ← play? book prompt (.shuffleOutcome [r 1, copy.ref.next])
    return done.library .one == [r 1, copy.ref.next] &&
      (pending done).contains (.ceaseCopy copy.ref.next) && done.stack.map StackObject.sourceRef == [original]) =
      some true := by decide +kernel

private def fizzleInset (kind : InsetKind) : Option (State Text) := do
  let body := AbilityBody.withTarget (.object (.inZone .battlefield)) fun _ => [.changeLife .controller 4]
  let card := {guide .hand with inset := some (inset kind body)}
  let target := {drawnLand with place := .battlefield .two, owner := .two}
  let cast ← play? book {cards := [card, target, drawnLand]}
    (.act .one (.cast (r 0) [.object (r 1)] (face := .inset kind)))
  replay book (cast.moveToTop (r 1) .exile) (passes .one)

/-- CR 608.2b, 716.3d, 721.3d. A spell that fails to resolve creates no
Adventure permission or Omen shuffle. -/
theorem failed_insets_go_to_graveyard :
    [InsetKind.adventure, .omen].all (fun kind => (fizzleInset kind).any fun s =>
      s.life.one == 20 && s.resolutionPrompt.isNone && s.library .one == [r 2] &&
      (s.board.lookup (r 0).next.next).any (fun card =>
        card.zone == .graveyard .one && card.card.adventuredFor.isNone && card.values.face.rulesNames == ["Guide"])) =
    true := by decide +kernel

private def prepFace := inset .preparation {instructions := [.changeLife .controller 3]} {generic := 1}
private def preparer (place : Place) : Card Text := {
  printed := {normal with cost := some {}, abilities := [.text (.staticRules {entersPrepared := true})]}
  inset := some prepFace
  place
  owner := .one }
private def prepEntry : Option (State Text) := do
  let before : State Text := {cards := [preparer .hand]}
  guard (!canProposeCast book before .one (r 0) [] (face := .inset .preparation))
  replay book before (.act .one (.cast (r 0) []) :: passes .one)

set_option maxRecDepth 6500 in
/-- CR 723.3a–c. Entry creates a surviving linked exile copy. Its cast
permission follows the permanent's controller and consumes preparation. -/
theorem preparation_tracks_control_and_consumes_on_cast : (do
    let entered ← prepEntry
    let permanent := (r 0).next.next
    let ref := r 1
    let copy ← entered.board.lookup ref
    guard (copy.zone == .exile && copy.card.kind == .cardCopy && copy.card.preparedFrom == some permanent &&
      copy.values.face == prepFace.face && copy.card.inset.isNone && !(pending entered).contains (.ceaseCopy ref) &&
      (entered.setPreparation permanent true) == entered)
    let control : Effect Text := {layer := .control, timestamp := 1, selector := .ref permanent, change := .setController .two}
    let stolen := {entered with effects := [control], mana := .both [.colorless]}
    guard (!canProposeCast book stolen .one ref [] &&
      !canProposeCast book {stolen with window := .priority .two} .two ref [] (face := .inset .preparation))
    let acting := {stolen with window := .priority .two}
    guard ((play? book acting (.act .two (.cast ref []))).isNone &&
      (acting.board.lookup permanent).any (fun o => o.card.preparedSpell == some ref))
    let move ← Play.prepareCast? book acting .two ref
    let cast ← play? book acting move
    let spell ← cast.board.lookup ref.next
    let original ← cast.board.lookup permanent
    let copied ← copyStackSpell? book cast spell.ref .one
    let clone ← copied.board.lookup (r 2)
    return spell.card.castInset == some .preparation && spell.controllerOrOwner == .two &&
      original.card.preparedSpell.isNone && cast.spellsCastThisTurn.two == 1 &&
      clone.card.castInset == some .preparation && clone.values.face == spell.values.face) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 723.2b, 723.3b–c. A token copy retains the inset and enters with an
independent preparation. Lockstep links retire only the affected exile copy. -/
theorem preparation_copy_and_retirement : (do
    let entered ← prepEntry
    let ref := (r 0).next.next
    let copied := createTokenCopies book entered [.one] ref 1
    let token ← copied.board.lookup (r 2)
    let exile ← token.card.preparedSpell
    guard (token.card.kind == .token && token.values.inset == some prepFace && exile == r 3 &&
      (copied.board.lookup exile).any (fun o => o.card.preparedFrom == some token.ref))
    let unprepared := copied.setPreparation token.ref false
    let departed := copied.moveToTop ref .graveyard
    let effect : Effect Text := {layer := .copy, timestamp := 1, selector := .ref ref, change := .copyFace forest}
    let changed := {copied with effects := [effect]}
    return (pending unprepared).contains (.ceaseCopy exile) &&
      !(pending unprepared).contains (.ceaseCopy (r 1)) &&
      (pending departed).contains (.ceaseCopy (r 1)) &&
      !(pending departed).contains (.ceaseCopy exile) &&
      (changed.board.lookup ref).any (fun o => o.values.inset.isNone && o.card.preparedSpell == some (r 1)) &&
      !(pending changed).contains (.ceaseCopy (r 1))) = some true := by decide +kernel

/-- CR 723.3a–b. A resolving instruction can prepare a live target, and a
later instruction can unprepare that same permanent before priority. -/
theorem preparation_instruction : (do
    let body := AbilityBody.withTarget (.object (.inZone .battlefield)) fun target =>
      [.setPrepared (.target target), .setPrepared (.target target) false]
    let spell : Card Text := {
      printed := {detour.face with abilities := [.text (.spell body)]}
      owner := .one
      place := .stack .one [.object (r 1)]}
    let after ← replay book {cards := [spell, preparer (.battlefield .one)]} (passes .one)
    return (after.board.lookup (r 1)).any (·.card.preparedSpell.isNone) &&
      pending after == [.ceaseCopy (r 2)]) = some true := by decide +kernel

#guard omenPrompt.any fun s => (XMage.roundTripState s).toOption == some s
#guard prepEntry.any fun s => (XMage.roundTripState s).toOption == some s

end Qedh.Tests.InsetSpells
