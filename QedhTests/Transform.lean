import Qedh.Game

namespace Qedh.Tests.Transform

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot, generation⟩

private def front : Face Unit :=
  {name := "Front", types := [.creature], cost := some {generic := 3}, stats := some ⟨2, 5⟩}

private def back : Face Unit :=
  {name := "Back", types := [.artifact, .creature], stats := some ⟨3, 6⟩}

private def field (printed : Face Unit) : Card Unit :=
  {printed, owner := .one, place := .battlefield .one}

private def doubleFaced : Card Unit :=
  {field front with transformingBack := some back}

private def spell (body : AbilityBody) (ts : List Target := []) : Card Unit :=
  {
    printed := {name := "Instant", types := [.instant], abilities := [.text (.spell body)]}
    owner := .one, place := .stack .one ts}

private def changeSpell (target : Ref) (change : FaceChange) : Card Unit :=
  spell (AbilityBody.withTarget (.permanent .any) fun obj => [.changeFace (.target obj) change]) [.object target]

private def passes : List Move := [.act .one .pass, .act .two .pass]

private def record (condition : Trigger) : Ability Unit := .text (.triggered condition {})

private def events (s : State Unit) : List GameEvent :=
  s.waiting.filterMap fun a => match a.origin with | .trigger _ e _ => some e | _ => none

/-- The incumbent stays in the same incarnation. Counters, damage, and
its existing continuous effects still apply to the new face. -/
theorem transforms_in_place : (do
    let s : State Unit := {
      cards := [{doubleFaced with counters := [.plusOne], damage := 2, tapped := true}, changeSpell (r 0) .transform]
      effects := [{layer := .ptModify, timestamp := 2, selector := .ref (r 0), change := .addStats ⟨2, 2⟩}]}
    let done ← replay .empty s passes
    let creature ← done.board.lookup (r 0)
    let departed ← (done.moveToTop (r 0) .graveyard).board.lookup (r 0 1)
    return creature.card.backFaceUp == some back && creature.manaValue == 3 &&
      creature.creatureStats == some ⟨6, 9⟩ && creature.card.damage == 2 &&
      creature.card.counters == [.plusOne] && creature.card.tapped &&
      creature.card.objectTimestamp > 2 && done.effects == s.effects &&
      ObjectFilter.backFaceUp.matches done.board creature &&
      departed.card.backFaceUp.isNone && departed.values.face.name == front.name) = some true := by decide

theorem converting_observes_resulting_characteristics : (do
    let observer := field {front with abilities := [
      record (.changesFace .any (some .transform)), record (.changesFace .any (some .convert)),
      record (.transformsInto (.hasType .artifact) .any), record (.enters .any)]}
    let s : State Unit := {cards := [{doubleFaced with kind := .token}, observer, changeSpell (r 0) .convert]}
    let changed ← replay .empty s passes
    let current ← changed.board.lookup (r 0)
    return changed.waiting.map (·.index) == [1, 2] &&
      events changed == [.faceChanged .convert (r 0), .faceChanged .convert (r 0)] &&
      current.card.backFaceUp == some back && current.card.faceChanges == 1) = some true := by decide

theorem physical_faces_and_copy_effects : (do
    let single := field front
    let invalid := {doubleFaced with transformingBack := some {back with types := [.sorcery]}}
    let state : State Unit := {cards := [single, invalid, doubleFaced]}
    let borrowed := {front with name := "Borrowed"}
    let s := {state with effects := [
      {layer := .copy, timestamp := 1, selector := .refs [r 0, r 2], change := .copyFace borrowed}]}
    let (turned, results) := s.turnFaces .empty s.board [r 0, r 1, r 2]
    let physical ← turned.board.lookup (r 2)
    let resetCopy ← ({turned with effects := []} : State Unit).board.lookup (r 2)
    return results == [r 2] && physical.values.face.name == borrowed.name &&
      resetCopy.values.face.name == back.name && turned.effects == s.effects) = some true := by decide

/-- The first of two resolving activations changes the face. The second
has the same source, but its earlier announcement makes the action fail. -/
theorem same_source_announcement_guard : (do
    let go := Ability.text (α := Unit) (.activated {} {instructions := [.changeFace .source .convert]})
    let s : State Unit := {cards := [{doubleFaced with printed.abilities := [go]}]}
    let activate := Move.act .one (.activate (r 0) 0 [])
    let finished ← replay .empty s ([activate, activate] ++ passes ++ passes)
    let current ← finished.board.lookup (r 0)
    return (current.card.faceChanges, current.card.backFaceUp)) = some (1, some back) := by decide

set_option maxRecDepth 4096 in
theorem delayed_registration_guard : (do
    let s : State Unit := {cards := [{doubleFaced with faceChanges := 5}]}
    let origin : StackObject Unit := .ability ⟨{
      id := 0, source := r 0, index := 0, key := none, controller := .one,
      origin := .activation {}, program := .fixed {}}, [], 0, []⟩
    let registered := s.registerDelayed origin (.begins .everyone (.step .endStep)) .once
      {instructions := [.changeFace .source .transform]}
    let (changed, _) := registered.turnFaces .empty registered.board [r 0]
    let triggered := recordEvent .empty changed (.stepBegan .one .endStep)
    let [ability] := triggered.waiting | none
    let finished ← replay .empty triggered ([.stackTriggers .one [.plain ability.id []]] ++ passes)
    return (ability.sourceFaceChanges, finished.faceChangeCount (r 0))) = some (5, 6) := by decide

private def dayCard : Card Unit :=
  {doubleFaced with
    printed.abilities := [.keyword .daybound]
    transformingBack := some {back with abilities := [.keyword .nightbound]}}

private def setDesignation (designation : DayNight) :=
  spell {instructions := [.setDayNight designation]}

theorem designation_and_previous_turn_counts : (do
    let s : State Unit := {cards := [dayCard]}
    let daylight := s.refreshDayNight .empty
    guard (s.dayNight.isNone && daylight.dayNight == some .day)
    let night := beginTurn {daylight with spellsCastThisTurn := ⟨0, 2⟩} .one 2
    guard (night.dayNight == some .night && night.faceChangeCount (r 0) == 1)
    let stillNight := beginTurn {night with spellsCastThisTurn := ⟨1, 2⟩} .two 3
    guard (stillNight.dayNight == some .night && stillNight.faceChangeCount (r 0) == 1)
    let day := beginTurn {stillNight with spellsCastThisTurn := ⟨1, 2⟩} .one 4
    guard (day.dayNight == some .day && day.faceChangeCount (r 0) == 2)
    let instructed ← replay .empty {day with cards := day.cards ++ [setDesignation .night]} passes
    return instructed.dayNight == some .night && instructed.faceChangeCount (r 0) == 3 &&
      (beginTurn ({cards := [], spellsCastThisTurn := ⟨2, 2⟩} : State Unit) .two 2).dayNight.isNone) = some true := by decide

theorem cleanup_uses_actual_casts : (do
    let instant := spell {}
    let inHand := {instant with place := .hand, printed.cost := some {}}
    let nightSide := {dayCard with backFaceUp := dayCard.transformingBack}
    let s : State Unit := {cards := [nightSide, inHand, inHand], dayNight := some .night}
    let announced ← replay .empty s ([.act .one (.cast (r 1) [])] ++ passes ++
      [.act .one (.cast (r 2) [])] ++ passes)
    let next := finishCleanup {announced with step := .cleanup}
    return announced.spellsCastThisTurn.one == 2 && next.active == .two && next.dayNight == some .day &&
      next.faceChangeCount (r 0) == 1 && next.spellsCastThisTurn == .both 0) = some true := by decide

theorem simultaneous_timestamps_in_player_order : (do
    let other := {dayCard with owner := .two, place := .battlefield .two}
    let s : State Unit := {cards := [other, dayCard], dayNight := some .day}
    let night := s.setDayNight .empty .night
    let active ← night.board.lookup (r 1)
    let nonactive ← night.board.lookup (r 0)
    return active.card.backFaceUp.isSome && nonactive.card.backFaceUp.isSome &&
      active.card.objectTimestamp < nonactive.card.objectTimestamp) = some true := by decide

theorem night_entry_and_ordinary_transform_prohibition : (do
    let observer := field {front with abilities := [record (.changesFace .any)]}
    let ready : State Unit := {cards := [{dayCard with place := .stack .one}, observer], dayNight := some .night}
    let entered ← replay .empty ready passes
    let arriving ← entered.board.lookup (r 0 1)
    guard (arriving.card.backFaceUp.isSome && arriving.card.faceChanges == 0 && entered.waiting.isEmpty)
    let attempted ← replay .empty {entered with cards := entered.cards ++ [changeSpell (r 0 1) .convert]} passes
    return attempted.faceChangeCount (r 0 1) == 0 &&
      (attempted.board.lookup (r 0 1)).any (·.card.backFaceUp.isSome)) = some true := by decide

theorem night_entry_rejects_sorcery_back : (do
    let dayCard := {dayCard with transformingBack := some {back with types := [.sorcery]}}
    let ready : State Unit := {cards := [{dayCard with place := .stack .one}], dayNight := some .night}
    let settled ← replay .empty ready passes
    let moved ← settled.board.lookup (r 0 1)
    return moved.zone == .graveyard .one && moved.card.backFaceUp.isNone) = some true := by decide

theorem nightbound_starts_night_unless_daybound :
    let nightSide := {dayCard with backFaceUp := dayCard.transformingBack}
    let lone : State Unit := {cards := [nightSide]}
    let both := {lone with cards := [nightSide, dayCard]}
    let night := lone.refreshDayNight .empty
    let day := both.refreshDayNight .empty
    night.dayNight == some .night && night.faceChangeCount (r 0) == 0 &&
      day.dayNight == some .day && day.faceChangeCount (r 0) == 1 &&
      day.faceChangeCount (r 1) == 0 := by decide

/-- A prohibition can hold a daybound creature on its front face at night.
Removing the prohibition lets the immediate daybound rule apply. -/
theorem active_prohibition_applies_in_both_directions : (do
    let law := field {front with abilities := [
      .text (.staticRules {prohibitions := [.transform (.ref (r 0))]})]}
    let ordinary : State Unit := {cards := [doubleFaced, law, changeSpell (r 0) .convert]}
    let noConversion ← replay .empty ordinary passes
    guard (noConversion.faceChangeCount (r 0) == 0)
    let s : State Unit := {cards := [dayCard, law], dayNight := some .day}
    let night := s.setDayNight .empty .night
    guard (night.dayNight == some .night && night.faceChangeCount (r 0) == 0)
    let allowed := night.observeGameTransition (night.moveToTop (r 1) .graveyard) .empty
    return allowed.dayNight == some .night && allowed.faceChangeCount (r 0) == 1) = some true := by decide

theorem phasing_precedes_day_night : (do
    let observer := field {front with abilities := [
      record (.phases .in_ .any), record (.dayNightChanges (some .day) (some .night)),
      record (.changesFace .any)]}
    let s : State Unit := {cards := [{dayCard with phasedOut := some ⟨.two, none⟩}, observer], dayNight := some .day}
    let next := beginTurn s .two 2
    return events next == [.phased .in_ (r 0) .one, .dayNightChanged (some .day) .night, .faceChanged .transform (r 0)] &&
      next.previousTurnSpellCount == some 0 && next.dayNightChecked &&
      (next.board.lookup (r 0)).any (·.card.backFaceUp.isSome)) =
    some true := by decide

end Qedh.Tests.Transform
