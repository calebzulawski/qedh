import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Surveil
open Cards

private def r (slot : Nat) : Ref := ⟨slot,0⟩
private def card (face : Face Text) (p : Player) (place : Place) (position := 0) : Card Text :=
  {printed := face, owner := p, place, position}
private def spell (instructions : List (Instruction [])) : Card Text :=
  card {name := "Library spell", types := [.instant], abilities := [.text (.spell {instructions})]}
    .one (.stack .one)
private def observer : Face Text := {
  name := "Observer", types := [.enchantment],
  abilities := [.text (.triggered (.surveils .everyone) {}), .text (.triggered (.scries .everyone) {}),
    .text (.triggered (.reveals .everyone .any) {})]}
private def allowance : Face Text := {
  name := "Extra look", types := [.enchantment], abilities := [.text (.staticRules {additionalSurveilCards := 2})]}
private def passes (p : Player := .one) : List Move := [.act p .pass, .act p.opponent .pass]
private def events (s : State Text) : List GameEvent :=
  s.waiting.filterMap fun a => match a.origin with | .trigger _ e _ => some e | _ => none

private def start (ops : List (Instruction [])) : State Text :=
  {cards := [spell ops, card forest .one .library 0, card forest .one .library 1,
    card forest .one .library 2, card forest .one .library 3, card observer .one (.battlefield .one)]}

/-- CR 701.25a. Partition the inspected cards, finish the event, then
execute the next instruction. Matches the graveyard/top and draw sequence
in the pinned Surveil2_YardTop case. -/
theorem partition_and_draw : (do
    let before := start [.surveil .controller (.constant 2), .drawCards .controller 1]
    let pending ← replay book before (passes .one)
    guard (pending.resolutionOffer? book == some ⟨some .one,.librarySplit .surveil [r 1,r 2]⟩ &&
      pending.librarySplitView? .two == none && pending.cards == before.cards && pending.waiting.isEmpty)
    let illegal : List LibrarySplit := [⟨[],[r 1]⟩,⟨[r 1],[r 1]⟩,⟨[r 1],[(r 2).next]⟩,⟨[r 1],[r 3]⟩]
    guard (illegal.all (fun split => (play? book pending (.splitLibrary .one split)).isNone))
    guard ((play? book pending (.splitLibrary .two ⟨[r 2],[r 1]⟩)).isNone &&
      (play? book pending (.chooseScry .one ⟨[r 2],[r 1]⟩)).isNone)
    let done ← play? book pending (.splitLibrary .one ⟨[r 2],[r 1]⟩)
    return done.library .one == [r 3,r 4] && events done == [.surveilled .one 2 [(r 1).next]] &&
      (done.board.lookup (r 1).next).any (·.zone == .graveyard .one) &&
      (done.board.lookup (r 2).next).any (·.zone == .hand .one)) = some true := by decide +kernel

/-- CR 701.25b. Two effects give independent allowances. A single elected
allowance enlarges the partition, and a card from that portion can go on top. -/
theorem optional_extra_cards : (do
    let before := start [.surveil .controller (.constant 1)]
    let source := card allowance .one (.battlefield .one)
    let opened ← replay book {before with cards := before.cards ++ [source,source]} (passes .one)
    guard (opened.resolutionOffer? book == some ⟨some .one,.chooseNumber (.oneOf [0,2,4])⟩ &&
      (play? book opened (.chooseNumber .one 1)).isNone)
    let base ← play? book opened (.chooseNumber .one 0)
    let expanded ← play? book opened (.chooseNumber .one 2)
    let all ← play? book opened (.chooseNumber .one 4)
    guard (base.librarySplitView? .one == some [r 1] &&
      expanded.librarySplitView? .one == some [r 1,r 2,r 3] &&
      all.librarySplitView? .one == some [r 1,r 2,r 3,r 4])
    let done ← play? book expanded (.splitLibrary .one ⟨[r 3,r 1],[r 2]⟩)
    return done.library .one == [(r 3).next,(r 1).next,r 4] && events done == [.surveilled .one 3 [(r 2).next]]) =
    some true := by decide +kernel

/-- CR 701.25c/d. Zero bypasses extra looks and emits no occurrence. A
positive instruction still completes and triggers with no cards to inspect. -/
theorem zero_and_empty : (do
    let before : State Text := {cards := [
      spell [.surveil .controller (.constant 0), .surveil .controller (.constant 4)],
      card allowance .one (.battlefield .one), card observer .one (.battlefield .one)]}
    let done ← replay book before (passes .one)
    return done.resolutionPrompt.isNone && events done == [.surveilled .one 0 []]) =
    some true := by decide +kernel

/-- CR 400.7, 701.25a/d. A replacement diverts a chosen card to exile.
The trigger sees only the actual graveyard arrival, and the continuation
can move that incarnation independently. -/
theorem actual_graveyard_arrivals : (do
    let replacement : Face Text := {
      name := "Creature exile", types := [.enchantment],
      abilities := [.exileInsteadOfGraveyard {owner := .opponents, object := .hasType .creature}]}
    let arrivals := Trigger.arrivesFromAnywhere {destination := .graveyard, grouping := .oneOrMore}
    let watcher := {observer with abilities := observer.abilities ++ [.text (.triggered arrivals {})]}
    let before : State Text := {cards := [
      spell [.withSurveilled .controller (.constant 2) (.returnToHand (.bound .boundObjects))],
      card grizzlyBears .one .library, card forest .one .library 1,
      card watcher .one (.battlefield .one), card replacement .two (.battlefield .two)]}
    let pending ← replay book before (passes .one)
    let done ← play? book pending (.splitLibrary .one ⟨[],[r 2,r 1]⟩)
    return (done.board.lookup (r 1).next).any (·.zone == .exile) &&
      (done.board.lookup (r 2).next.next).any (·.zone == .hand .one) &&
      events done == [.changedZones [⟨r 2,.library .one,.graveyard .one,.one⟩],
        .surveilled .one 2 [(r 2).next], .changedZones [⟨r 0,.stack,.graveyard .one,.one⟩]]) =
    some true := by decide +kernel

private def simultaneous : Option (State Text) := do
  let before : State Text := {active := .two, window := .priority .two, cards := [
    spell [.surveil .eachPlayer (.constant 1)], card forest .one .library,
    card forest .two .library, card observer .one (.battlefield .one)]}
  replay book before (passes .two)

/-- CR 101.4. Wait for every participant's choice before moving cards. -/
theorem simultaneous_partitions : (do
    let opened ← simultaneous
    guard (opened.librarySplitView? .one == some [r 1] && opened.librarySplitView? .two == some [r 2])
    let pending ← play? book opened (.splitLibrary .two ⟨[],[r 2]⟩)
    guard (pending.cards == opened.cards && pending.waiting.isEmpty &&
      pending.resolutionOffer? book == some ⟨some .one,.librarySplit .surveil [r 1]⟩)
    let after ← play? book pending (.splitLibrary .one ⟨[],[r 1]⟩)
    return events after == [.surveilled .two 1 [(r 2).next],.surveilled .one 1 [(r 1).next]] &&
      (after.board.lookup (r 2).next).any (·.zone == .graveyard .two)) = some true := by decide +kernel

#guard (do
  let opened ← simultaneous
  let pending ← play? book opened (.splitLibrary .two ⟨[],[r 2]⟩)
  let saved ← (XMage.roundTripState pending).toOption
  return saved == pending) == some true

end Qedh.Tests.Surveil
