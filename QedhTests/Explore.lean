import QedhTests.XMage.Snapshot
import QedhTests.XMage.Catalog

namespace Qedh.Tests.Explore
open Cards

set_option maxRecDepth 6500

private def r (slot : Nat) : Ref := ⟨slot,0⟩
private def card (face : Face Text) (owner : Player) (place : Place) (position := 0) : Card Text :=
  {printed := face, owner, place, position}
private def spell (op : Instruction []) : Card Text :=
  card {name := "Explore spell", types := [.instant], abilities := [.text (.spell {instructions := [op]})]}
    .one (.stack .one)
private def passes (first : Player := .one) : List Move := [.act first .pass,.act first.opponent .pass]
private def observer (trigger : Trigger := .explores .everyone) : Card Text :=
  card {name := "Explore watcher", types := [.enchantment], abilities := [.text (.triggered trigger {})]}
    .one (.battlefield .one)
private def explores (s : State Text) : List ExploreEvent := s.waiting.filterMap fun a =>
  match a.origin with | .trigger _ (.explored e) _ => some e | _ => none

private def exploreSingle (reveal : List (Card Text)) : Option (State Text) :=
  let objects := [spell (.explore (.one (.specific (r 1)))),
    card grizzlyBears .one (.battlefield .one), observer (.explores .everyone)]
  replay book {cards := objects ++ reveal} (passes .one)

theorem revealing_land_is_not_drawing : (do
    let done ← exploreSingle [card forest .one .library]
    return done.resolutionPrompt.isNone && done.drawsThisTurn.one == 0 &&
      (done.board.lookup (r 3).next).any (·.zone == .hand .one) &&
      (done.board.lookup (r 1)).any (·.card.counters.isEmpty) &&
      explores done == [⟨r 1,.one,.land (r 3)⟩]) = some true := by decide +kernel

/-- CR 701.44a/b. Reveal publicly, add the counter, then wait for the
optional placement. The completed exploration triggers in either branch. -/
theorem nonland_choice : (do
    let waiting ← exploreSingle [card grizzlyBears .one .library]
    guard (waiting.resolutionOffer? book == some ⟨some .one,.confirm [true,false]⟩ &&
      (waiting.inspectionView? .two (r 3)).isSome &&
      (waiting.board.lookup (r 1)).any (·.card.counters == [.plusOne]) && (explores waiting).isEmpty)
    let kept ← play? book waiting (.confirm .one false)
    let buried ← play? book waiting (.confirm .one true)
    return kept.library .one == [r 3] && (kept.inspectionView? .two (r 3)).isNone &&
      (buried.library .one).isEmpty && (buried.board.lookup (r 3).next).any (·.zone == .graveyard .one) &&
      explores kept == [⟨r 1,.one,.nonland (r 3)⟩] && explores kept == explores buried) = some true := by decide +kernel

theorem empty_exploration : (do
    let done ← exploreSingle []
    return done.resolutionPrompt.isNone && !done.failedDraw.one &&
      (done.board.lookup (r 1)).any (·.card.counters == [.plusOne]) &&
      explores done == [⟨r 1,.one,.empty⟩]) = some true := by decide +kernel

/-- CR 701.44c. The former controller explores, and a replacement
incarnation of that permanent receives no counter. The observer can still
match the original explorer's creature characteristics. -/
theorem departed_explorer : (do
    let action : Instruction [] := .bindObject (.exile (.specific (r 1))) fun exiled =>
      .sequence (.putOnBattlefield exiled .controller) (.explore (.one (.specific (r 1))))
    let before : State Text := {cards := [
      spell action, card grizzlyBears .one (.battlefield .two), card forest .one .library,
      card grizzlyBears .two .library, observer (.explores .everyone (.matching (.hasType .creature)) .nonland)]}
    let pending ← replay book before (passes .one)
    guard (pending.resolutionOffer? book == some ⟨some .two,.confirm [true,false]⟩)
    let done ← play? book pending (.confirm .two true)
    let [ability] := done.waiting | none
    return explores done == [⟨r 1,.two,.nonland (r 3)⟩] &&
      (ability.lastKnown.lookup (r 1)).any (·.values.controller == some .two) &&
      (done.board.lookup (r 1).next.next).any (fun o =>
        o.values.controller == some .one && o.card.counters.isEmpty) &&
      (done.board.lookup (r 3).next).any (·.zone == .graveyard .two) && done.library .one == [r 2]) =
    some true := by decide +kernel

/-- A triggered instruction can use its own source's last known information
even when the source left before resolution began. -/
theorem departed_source : (do
    let creature := {grizzlyBears with abilities :=
      [.text (.triggered .selfEnters {instructions := [.explore .source]})]}
    let before : State Text := {cards := [card creature .one (.battlefield .one),
      card forest .one .library, observer (.explores .everyone)]}
    let triggered := recordEvent book before (.enteredBattlefield (r 0))
    let stacked ← play? book triggered (.stackTriggers .one [.plain 0])
    let exiled := exileTogether book stacked [r 0]
    let done ← replay book exiled (passes .one)
    return explores done == [⟨r 0,.one,.land (r 1)⟩] &&
      (done.board.lookup (r 1).next).any (·.zone == .hand .one)) = some true := by decide +kernel

/-- A phased-out explorer remains visible through the stacked ability's
last known information, including to a creature-specific watcher. -/
theorem phased_out_source : (do
    let creature := {grizzlyBears with abilities :=
      [.text (.triggered .selfEnters {instructions := [.explore .source]})]}
    let before : State Text := {cards := [card creature .one (.battlefield .one),
      card grizzlyBears .one .library,
      observer (.explores .everyone (.matching (.hasType .creature)) .nonland)]}
    let triggered := recordEvent book before (.enteredBattlefield (r 0))
    let stacked ← play? book triggered (.stackTriggers .one [.plain 0])
    let hidden := stacked.applyPhasing book [r 0] []
    let pending ← replay book hidden (passes .one)
    guard (pending.resolutionOffer? book == some ⟨some .one,.confirm [true,false]⟩)
    let done ← play? book pending (.confirm .one true)
    let returned := done.applyPhasing book [] [r 0]
    return explores done == [⟨r 0,.one,.nonland (r 1)⟩] &&
      (done.board.lookup (r 1).next).any (·.zone == .graveyard .one) &&
      (returned.board.lookup (r 0)).any (·.card.counters.isEmpty)) = some true := by decide +kernel

theorem nicanzil_land_choice : (do
    let nicanzil ← XMage.catalog.find? (·.name == "Nicanzil, Current Conductor")
    let before : State Text := {cards := [spell (.explore (.one (.specific (r 1)))),
      card grizzlyBears .one (.battlefield .one), card nicanzil .one (.battlefield .one),
      card forest .one .library, card forest .one .hand]}
    let explored ← replay book before (passes .one)
    let pending ← replay book explored (.stackTriggers .one [.plain 0] :: passes .one)
    guard (pending.resolutionOffer? book == some ⟨some .one,.confirm [true,false]⟩)
    let declined ← play? book pending (.confirm .one false)
    let accepted ← play? book pending (.confirm .one true)
    guard (accepted.resolutionOffer? book == some ⟨some .one,.selectObject [(r 3).next,r 4]⟩)
    let placed ← play? book accepted (.selectObject .one (r 3).next)
    return (declined.board.lookup (r 3).next).any (·.zone == .hand .one) &&
      (placed.board.lookup (r 3).next.next).any (fun o => o.zone == .battlefield && o.card.tapped) &&
      (placed.board.lookup (r 4)).any (·.zone == .hand .one)) = some true := by decide +kernel

private def simultaneous : Option (State Text) := do
  let action : Instruction [] := .withSelection (.permanents (.hasType .creature)) .all
    (.sequence (.exileObjects (.one (.specific (r 1)))) (.explore (.bound .boundObjects)))
  let before : State Text := {active := .two, window := .priority .two, cards := [
    spell action, card grizzlyBears .one (.battlefield .two), card grizzlyBears .two (.battlefield .two),
    card grizzlyBears .one (.battlefield .one), card grizzlyBears .two .library,
    card forest .two .library 1, card forest .one .library, observer (.explores .everyone)]}
  replay book before (passes .two)

/-- CR 701.44d. APNAP is checked before each exploration. Choosing a
departed explorer is legal, and the next explorer sees the updated library. -/
theorem simultaneous_order : (do
    let pending ← simultaneous
    guard (pending.resolutionOffer? book == some ⟨some .two,.selectObject [r 1,r 2]⟩ &&
      (play? book pending (.selectObject .one (r 3))).isNone &&
      (play? book pending (.selectObject .two (r 1).next)).isNone)
    let chosen ← play? book pending (.selectObject .two (r 1))
    guard (chosen.resolutionOffer? book == some ⟨some .two,.confirm [true,false]⟩ &&
      (explores chosen).isEmpty)
    let done ← play? book chosen (.confirm .two true)
    return explores done == [⟨r 1,.two,.nonland (r 4)⟩,⟨r 2,.two,.land (r 5)⟩,⟨r 3,.one,.land (r 6)⟩] &&
      (done.board.lookup (r 4).next).any (·.zone == .graveyard .two) &&
      (done.board.lookup (r 5).next).any (·.zone == .hand .two) &&
      (done.board.lookup (r 6).next).any (·.zone == .hand .one)) = some true := by decide +kernel

#guard (do
  let prompt ← simultaneous
  let restored ← (XMage.roundTripState prompt).toOption
  let selected ← play? book restored (.selectObject .two (r 1))
  return restored == prompt && selected.resolutionPrompt.isSome) == some true

/-- CR 111.10s. A Map enters as the predefined artifact token. Its
activation checks timing and control of the target, then pays and resolves. -/
theorem map_activation : (do
    let before : State Text := {cards := [spell (.createNamedTokens .controller (.predefined .map) 1),
      card grizzlyBears .one (.battlefield .one), card grizzlyBears .two (.battlefield .two),
      card forest .one .library, observer (.explores .everyone)], mana := ⟨[.colorless],[]⟩}
    let made ← replay book before (passes .one)
    let token ← made.board.lookup (r 5)
    guard (token.card.isToken && token.values.face.name == "Map" && token.values.face.types == [.artifact] &&
      token.values.face.colors.isEmpty)
    let activate := fun which => Move.act .one (.activate (r 5) 0 [.object which]) {spent := [.colorless]}
    guard ((play? book made (activate (r 2))).isNone &&
      (play? book {made with step := .endStep} (activate (r 1))).isNone)
    let paid ← play? book made (activate (r 1))
    guard (paid.mana.one.isEmpty && (paid.board.lookup (r 5).next).any (·.zone == .graveyard .one))
    let done ← replay book paid (.stateBased [] :: passes .one)
    return explores done == [⟨r 1,.one,.land (r 3)⟩] &&
      (done.board.lookup (r 3).next).any (·.zone == .hand .one)) = some true := by decide +kernel

end Qedh.Tests.Explore
