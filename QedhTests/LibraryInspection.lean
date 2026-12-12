import QedhTests.XMage.Snapshot

namespace Qedh.Tests.LibraryInspection

open Cards

private def r (slot : Nat) : Ref := ⟨slot, 0⟩

private def start (op : Instruction []) (abilities : List (Ability Text) := []) : State Text :=
  let spell : Face Text := {
    name := "Inspect cards", types := [.instant], abilities := [.text (.spell {instructions := [op]})]}
  let watcher : Face Text := {name := "Watcher", types := [.artifact], abilities}
  {cards := [
    {printed := spell, owner := .one, place := .stack .one},
    {printed := forest, owner := .one, place := .library},
    {printed := grizzlyBears, owner := .one, place := .library, position := 1},
    {printed := forest, owner := .one, place := .library, position := 2},
    {printed := forest, owner := .one, place := .library, position := 3},
    {printed := watcher, owner := .two, place := .battlefield .two}]}

private def openResolution (op : Instruction []) (abilities : List (Ability Text) := []) : Option (State Text) :=
  replay book (start op abilities) [.act .one .pass, .act .two .pass]

private def sees (s : State Text) (viewer : Player) (ref : Ref) : Bool :=
  (s.inspectionView? viewer ref).isSome

private def events (s : State Text) : List GameEvent :=
  s.waiting.filterMap fun a => match a.origin with | .trigger _ event _ => some event | _ => none

private def pause (chooser : SinglePlayer slots) : Instruction slots :=
  .chooseNumber chooser (.constant 0) (some (.constant 0)) .nothing

private def revealTop (n : Nat) : Instruction [] :=
  .revealCards .controller (.topOfLibrary .controller (.constant n))

private def handChoice (access : InspectionAccess []) : Option (State Text) :=
  openResolution (.withInspection access (.topOfLibrary .controller (.constant 2))
    (.withSelection (.bound .boundObjects) (.chooseOne .controller) (.returnToHand (.bound .boundObjects))))
    [.text (.triggered (.arrivesFromAnywhere {destination := .hand, object := .matching .isCard}) {})]

set_option maxRecDepth 6500 in
/-- CR 701.20a/e, 603.10a. One player or both can view the cards during
the same choice. Only the public reveal makes the hand arrival visible to
the watcher. Both grants end when the effect finishes. -/
theorem inspection_controls_visibility_and_lookback : (do
    let shown ← handChoice (.reveal .controller)
    let looked ← handChoice (.look .controller)
    guard (Play.decision shown book == .selectObject .one [r 1, r 2] && shown.cards.drop 1 == looked.cards.drop 1 &&
      sees shown .one (r 2) && sees shown .two (r 2) && !sees shown .two (r 3) &&
      sees looked .one (r 2) && !sees looked .two (r 2))
    let publicly ← play? book shown (.selectObject .one (r 1))
    let privately ← play? book looked (.selectObject .one (r 1))
    let [arrival] := events publicly | none
    return arrival == .changedZones [⟨r 1, .library .one, .hand .one, .one⟩] && arrival.publicArrivals.isEmpty &&
      (events privately).isEmpty && publicly.cards.drop 1 == privately.cards.drop 1 &&
      sees publicly .one (r 1).next && !sees publicly .two (r 1).next &&
      !sees publicly .one (r 2) && !sees privately .one (r 2) &&
      publicly.inspections.isEmpty && privately.inspections.isEmpty) = some true := by decide +kernel

#guard (do
  let shown ← handChoice (.reveal .controller)
  let loaded ← (XMage.roundTripState shown).toOption
  let choice := Move.selectObject .one (r 1)
  return loaded == shown && (play? book loaded choice).isSome && play? book loaded choice == play? book shown choice) == some true

set_option maxRecDepth 6500 in
/-- CR 701.20a/c. Revealing an already revealed card produces another
event. Each grant lasts independently through its own instructions. -/
theorem nested_reveals_end_separately : (do
    let op : Instruction [] := .sequence
      (.withRevealed .controller (.topOfLibrary .controller (.constant 1)) fun top => .sequence
        (.withRevealed .controller top fun _ => pause (.opponentOf .controller)) (pause .controller))
      (pause .controller)
    let observed ← openResolution op [.text (.triggered (.reveals .everyone .any) {})]
    guard (events observed ==
      [.revealed .one (r 1), .revealed .one (r 1)])
    let first ← openResolution op
    guard (sees first .two (r 1) && first.inspections.length == 2)
    let second ← play? book first (.chooseNumber .two 0)
    guard (sees second .two (r 1) && second.inspections.length == 1)
    let outside ← play? book second (.chooseNumber .one 0)
    guard (!sees outside .one (r 1) && !sees outside .two (r 1) && outside.inspections.isEmpty)
    let done ← play? book outside (.chooseNumber .one 0)
    return done.resolutionPrompt.isNone && !sees done .two (r 1)) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 701.20a. Each original occurrence keeps the card visible while it
waits and while it resolves. Resolving one occurrence leaves the other grant.
A copy preserves the captured event and supplies no grant of its own. -/
theorem reveal_lasts_until_the_original_triggers_leave : (do
    let watch := Ability.text (.triggered (.reveals .everyone .any) {instructions := [pause .controller]})
    let waiting ← openResolution (revealTop 1) [watch, watch]
    let [first, second] := waiting.waiting | none
    guard (waiting.inspections.isEmpty && sees waiting .one (r 1) && sees waiting .two (r 1))
    let placed ← play? book waiting (.stackTriggers .two [.plain first.id, .plain second.id])
    guard (placed.waiting.isEmpty && sees placed .two (r 1) &&
      placed.stackAbilities.map (·.revealedCards) == [[r 1], [r 1]])
    let resolving ← replay book placed [.act .one .pass, .act .two .pass]
    guard (resolving.resolutionPrompt.isSome && sees resolving .one (r 1))
    let oneLeft ← play? book resolving (.chooseNumber .two 0)
    guard (sees oneLeft .two (r 1) && oneLeft.stackAbilities.map (·.ability.id) == [first.id])
    let copied ← copyStackObject? book oneLeft (.ability first.id) .one
    let countered := counterStackObject book copied (.ability first.id)
    let [copy] := countered.stackAbilities | none
    let last ← replay book oneLeft [.act .one .pass, .act .two .pass, .chooseNumber .two 0]
    return copy.ability.origin == first.origin && copy.revealedCards.isEmpty &&
      !sees countered .one (r 1) && !sees countered .two (r 1) && last.stackAbilities.isEmpty &&
      !sees last .one (r 1) && !sees last .two (r 1)) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 701.20a and 603.3d. A reveal keeps the card visible while the ability
waits. The first trigger placement checkpoint drops a trigger without targets. -/
theorem omitted_trigger_ends_the_reveal : (do
    let body : AbilityBody := {
      targetSlots := [.object (.both (.inZone .battlefield) (.hasType .creature))]}
    let waiting ← openResolution (revealTop 1) [.text (.triggered (.reveals .everyone .any) body)]
    let [trigger] := waiting.waiting | none
    guard (sees waiting .two (r 1) && waiting.canOmitTrigger trigger)
    let omitted ← play? book waiting (.stackTriggers .two [.plain trigger.id])
    return omitted.waiting.isEmpty && omitted.stackAbilities.isEmpty && !sees omitted .two (r 1)) =
    some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 701.20a and 603.7b. Both simultaneous candidates remain visible while
the controller can choose the event. Only the chosen cause keeps its reveal. -/
theorem delayed_trigger_retains_the_chosen_reveal : (do
    let op : Instruction [] := .sequence (.delay (.reveals .everyone .any) .once [] .nothing) (revealTop 2)
    let waiting ← openResolution op
    let [trigger] := waiting.waiting | none
    guard (sees waiting .two (r 1) && sees waiting .two (r 2) &&
      trigger.delayed.any (fun d => d.alternatives == [.revealed .one (r 2)]))
    let placed ← play? book waiting (.stackTriggers .one [.mk trigger.id [] none (some 1)])
    let [entry] := placed.stackAbilities | none
    return !sees placed .two (r 1) && sees placed .two (r 2) && entry.revealedCards == [r 2]) =
    some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 603.2f. A card in the same reveal batch can observe its peers. A card
that stays hidden through the reveal cannot create an occurrence. -/
theorem only_visible_sources_observe_a_reveal : (do
    let text := AbilityText.scoped (.only [.library]) (.triggered (.reveals .everyone (.ref (r 2))) {})
    let initial := start .nothing
    let hidden := (initial.edit (r 1) fun c => {c with printed.abilities := [.text text]}).edit (r 3)
      fun c => {c with printed.abilities := [.text text]}
    let single := revealCards book hidden .one [r 2]
    guard (single.waiting.isEmpty && !sees single .two (r 2))
    let simultaneous := revealCards book hidden .one [r 1, r 2]
    let [trigger] := simultaneous.waiting | none
    return trigger.source == r 1 && sees simultaneous .two (r 2) &&
      !sees simultaneous .two (r 1) && !sees simultaneous .two (r 3)) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 701.20d. A waiting trigger keeps its captured event when its card
is shuffled. It cannot expose the new incarnation in the library. -/
theorem shuffle_breaks_waiting_trigger_visibility : (do
    let op : Instruction [] := .sequence (revealTop 1) (.shuffleLibrary .controller .controller)
    let waiting ← openResolution op [.text (.triggered (.reveals .everyone .any) {})]
    guard (sees waiting .two (r 1))
    let shuffled ← play? book waiting (.shuffleOutcome [r 2, r 1, r 3, r 4])
    let [trigger] := shuffled.waiting | none
    let placed ← play? book shuffled (.stackTriggers .two [.plain trigger.id])
    return !sees shuffled .two (r 1) && !sees shuffled .two (r 1).next &&
      !sees placed .two (r 1).next && placed.library .one == [r 2, (r 1).next, r 3, r 4] &&
      trigger.origin.revealedCard? == some (r 1)) = some true := by decide +kernel

#guard (do
  let waiting ← openResolution (revealTop 1) [.text (.triggered (.reveals .everyone .any) {})]
  let trigger ← waiting.waiting.head?
  let placed ← play? book waiting (.stackTriggers .two [.plain trigger.id])
  let loadedWaiting ← (XMage.roundTripState waiting).toOption
  let loadedStack ← (XMage.roundTripState placed).toOption
  return loadedWaiting == waiting && loadedStack == placed &&
    sees loadedWaiting .two (r 1) && sees loadedStack .two (r 1)) == some true

-- Older activation snapshots stored their reveal as a flag on the entry.
#guard (
  let ability : AbilityInstance Text := {
    id := 0, source := r 1, index := 0, key := none, controller := .one,
    origin := .activation {}, program := .fixed {}}
  let old := Lean.Json.mkObj [
    ("ability", Lean.toJson ability), ("targets", .arr #[]), ("position", Lean.toJson (0 : Nat)),
    ("revealsSource", .bool true)]
  let expected : StackedAbility Text := ⟨ability, [], 0, [r 1]⟩
  (Lean.fromJson? old).toOption == some expected)

set_option maxRecDepth 6500 in
/-- CR 701.20d. Shuffle outcomes renew inspected participants, including
when the random outcome preserves their positions. Held cards stay visible. -/
theorem shuffling_ends_inspection_of_participants : (do
    let op : Instruction [] := .withRevealed .controller (.topOfLibrary .controller (.constant 3)) fun _ =>
      .sequence (.shuffleLibrary .controller .controller (.exceptFound (.one (.specific (r 1))))) (pause .controller)
    let shuffle ← openResolution op [.text (.triggered (.arrivesFromAnywhere {destination := .library}) {})]
    guard (Play.decision shuffle book == .shuffleOutcome .one && sees shuffle .two (r 2))
    let swapped ← play? book shuffle (.shuffleOutcome [r 1, r 3, r 2, r 4])
    let same ← play? book shuffle (.shuffleOutcome [r 1, r 2, r 3, r 4])
    return swapped.library .one == [r 1, (r 3).next, (r 2).next, r 4] &&
      same.library .one == [r 1, (r 2).next, (r 3).next, r 4] &&
      sees swapped .two (r 1) && sees same .two (r 1) && !sees swapped .one (r 2) &&
      !sees swapped .two (r 2).next && !sees same .two (r 2).next &&
      (events swapped).isEmpty && (events same).isEmpty) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 701.20d/e. A private look has the same identity rule. Keeping the
looked-at cards in order preserves the grant. Swapping them ends it. -/
theorem deterministic_reordering_ends_private_look : (do
    let op : Instruction [] := .withLookedAt .controller (.topOfLibrary .controller (.constant 2)) fun _ =>
      .sequence (.scry .controller (.constant 2)) (pause .controller)
    let scry ← openResolution op [.text (.triggered (.reveals .everyone .any) {})]
    guard (sees scry .one (r 1) && !sees scry .two (r 1))
    let swapped ← play? book scry (.chooseScry .one ⟨[r 2, r 1], []⟩)
    let same ← play? book scry (.chooseScry .one ⟨[r 1, r 2], []⟩)
    return swapped.library .one == [(r 2).next, (r 1).next, r 3, r 4] &&
      (swapped.board.lookup (r 1)).isNone && !sees swapped .one (r 1).next &&
      same.library .one == [r 1, r 2, r 3, r 4] && sees same .one (r 1) && !sees same .two (r 1) &&
      (events swapped).isEmpty && (events same).isEmpty) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 701.20d. Inserting a card above an inspected one keeps that grant.
Moving the inspected card itself past the rest of the library ends it. -/
theorem library_insertion_and_reposition_have_distinct_identity : (do
    let op : Instruction [] := .withRevealed .controller (.topOfLibrary .controller (.constant 1)) fun top =>
      .sequence (.putInLibrary (.one (.specific (r 5))) (.belowTop (.constant 0))) <|
        .sequence (pause .controller) (.sequence (.putInLibrary top .bottom) (pause .controller))
    let initial := start op
    let inserted : State Text := {initial with
      cards := initial.cards.set 5 {printed := forest, owner := .one, place := .hand}}
    let first ← replay book inserted [.act .one .pass, .act .two .pass]
    guard (first.library .one == [(r 5).next, r 1, r 2, r 3, r 4] && sees first .two (r 1))
    let moved ← play? book first (.chooseNumber .one 0)
    return moved.library .one == [(r 5).next, r 2, r 3, r 4, (r 1).next] &&
      !sees moved .one (r 1).next && !sees moved .two (r 1).next) = some true := by decide +kernel

end Qedh.Tests.LibraryInspection
