import Qedh.Play
import QedhTests.XMage.Snapshot

namespace Qedh.Tests.PilesAndNumbers

open Cards

private def r (slot : Nat) : Ref := ⟨slot, 0⟩

private def effectSpell (op : Instruction []) : Card Text :=
  {printed := {name := "Resolution test", types := [.instant], abilities := [.text (.spell {instructions := [op]})]}
   owner := .one, place := .stack .one}

private def resolve (cards : List (Card Text)) (op : Instruction []) : Option (State Text) :=
  replay book {cards := effectSpell op :: cards} [.act .one .pass, .act .two .pass]

private def chooseLife : Instruction [] :=
  .chooseAnyNumber (.opponentOf .controller) fun n => .adjustLife .controller .gain n

set_option maxRecDepth 6500 in
/-- CR 107.1c, 608.2d. The specified player can choose zero or an arbitrarily
large integer. The continuation receives the answer in its own lexical slot. -/
theorem unbounded_number_from_the_named_player : (do
    let offered ← resolve [] (.sequence chooseLife (.changeLife .controller 1))
    guard (Play.decision offered book == .resolution (some .two) (.chooseNumber (.range 0 none)) &&
      offered.life.one == 20 && (play? book offered (.chooseNumber .one 7)).isNone &&
      (play? book offered (.confirm .two true)).isNone)
    let zero ← play? book offered (.chooseNumber .two 0)
    let big ← play? book offered (.chooseNumber .two 100000000000000000000)
    return zero.life.one == 21 && big.life.one == 100000000000000000021 &&
      zero.stack.isEmpty && big.stack.isEmpty) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- A statement of bounds captures their values before suspending resolution. -/
theorem number_bounds_are_inclusive : (do
    let body : Instruction [] := .chooseNumber .controller (.constant 2) (some (.lifeTotal .controller))
      (.adjustLife .controller .lose (.bound .boundNumber))
    let offered ← resolve [] body
    guard (Play.decision offered book == .resolution (some .one) (.chooseNumber (.range 2 (some 20))) &&
      (play? book offered (.chooseNumber .one 1)).isNone && (play? book offered (.chooseNumber .one 21)).isNone)
    let low ← play? book offered (.chooseNumber .one 2)
    let high ← play? book offered (.chooseNumber .one 20)
    return low.life.one == 18 && high.life.one == 0) = some true := by decide +kernel

private def libraryCard (position : Nat) : Card Text :=
  {printed := forest, place := .library, position, owner := .one}

private def revealAndChoose : Instruction [] :=
  .withRevealed .controller (.topOfLibrary .controller (.constant 3)) fun top =>
    .bindPiles top (.opponentOf .controller) (.constant 2) fun groups =>
      .choosePile groups .controller
        (.returnToHand (.pile (groups.weaken .numberResult) (.bound .boundNumber)))

private def revealPosition : Option (State Text) :=
  resolve ([1, 0, 2, 3].map libraryCard) revealAndChoose

set_option maxRecDepth 6500 in
/-- CR 700.3a–d. The opponent partitions the revealed cards. The chooser
can select an empty pile. Dividing and choosing preserve zone order and
object identities until a later instruction moves those cards. -/
theorem divide_and_choose_library_piles : (do
    let split ← revealPosition
    let eligible := [r 2, r 1, r 3]
    let oldOrder := eligible ++ [r 4]
    let submitted := [[], [r 3, r 2, r 1]]
    guard (Play.decision split book == .resolution (some .two) (.dividePiles ⟨eligible, 2, {}⟩) &&
      split.library .one == oldOrder &&
      (play? book split (.dividePiles .one submitted)).isNone)
    let illegal := [[eligible], [[], [r 1, r 2]], [[r 2], eligible], [[r 4], eligible]]
    guard (illegal.all (fun piles => (play? book split (.dividePiles .two piles)).isNone))
    let choose ← play? book split (.dividePiles .two submitted)
    guard (choose.cards == split.cards && choose.library .one == oldOrder &&
      Play.decision choose book == .resolution (some .one) (.chooseNumber (.pile submitted)) &&
      (play? book choose (.chooseNumber .two 0)).isNone &&
      (play? book choose (.chooseNumber .one 2)).isNone)
    let empty ← play? book choose (.chooseNumber .one 0)
    let full ← play? book choose (.chooseNumber .one 1)
    return empty.library .one == oldOrder && full.library .one == [r 4] &&
      eligible.all (fun card => full.board.lookup card == none &&
        (full.board.lookup card.next).any (·.zone == .hand .one))) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 700.3b–c, 700.7. Grouped cards stay individual objects. An instruction
that follows the group still sees the same incarnation after its type changes. -/
theorem grouping_survives_a_characteristic_change : (do
    let creature : Card Text := {
      printed := {grizzlyBears with types := [.creature, .artifact]}, place := .battlefield .one, owner := .one}
    let body : Instruction [] := .bindPiles (.permanents (.hasType .creature)) .controller (.constant 2) fun groups =>
      .choosePile groups (.opponentOf .controller) <|
        let selection := ObjectSelection.pile (groups.weaken .numberResult) (.bound .boundNumber)
        .sequence (.untilEndOfTurn selection (.typeLine [.removeTypes [.creature]]))
          (.sequence (.chooseNumber .controller (.constant 0) (some (.constant 0)) .nothing) (.returnToHand selection))
    let shown ← resolve [creature] body
    let picked ← play? book shown (.dividePiles .one [[r 1], []])
    let changed ← play? book picked (.chooseNumber .two 0)
    let artifact ← changed.board.lookup (r 1)
    guard (artifact.zone == .battlefield && artifact.values.face.types == [.artifact])
    let done ← play? book changed (.chooseNumber .one 0)
    return (done.board.lookup (r 1).next).any (·.zone == .hand .one)) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 107.3f, 700.7. A resolving ability can bind a text-only X. Its
reference to its own incarnation also survives a prior change of type and
the loss of the ability on the permanent. -/
theorem resolving_x_and_source_identity : (do
    let body : AbilityBody := {instructions := [
      .untilEndOfTurn .source (.typeLine [.removeTypes [.creature]]) [.removeAbilities],
      .chooseAnyNumber .controller fun x =>
        .sequence (.adjustLife .controller .gain x) (.returnToHand .source)]}
    let source : Card Text := {
      printed := {grizzlyBears with types := [.creature, .artifact], abilities := [.text (.activated {} body)]}
      owner := .one
      place := .battlefield .one}
    let offered ← replay book {cards := [source]} [
      .act .one (.activate (r 0) 0 []), .act .one .pass, .act .two .pass]
    let object ← offered.board.lookup (r 0)
    guard (object.values.face.types == [.artifact] && object.values.face.abilities.isEmpty &&
      Play.decision offered book == .resolution (some .one) (.chooseNumber (.range 0 none)))
    let done ← play? book offered (.chooseNumber .one 8)
    return done.life.one == 28 && (done.board.lookup (r 0).next).any (·.zone == .hand .one)) =
    some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 700.3c. A later instruction reads the divided objects with their
original graveyard positions, even if the partition lists them in reverse. -/
theorem graveyard_order_stays_fixed : (do
    let c : Card Text := {printed := forest, owner := .one, place := .graveyard}
    let body : Instruction [] := .bindPiles (.cardsIn .graveyard .controller) .controller (.constant 3) fun groups =>
      .choosePile groups .controller .nothing
    let offered ← resolve [{c with position := 2}, {c with position := 1}, c] body
    let chosen ← play? book offered (.dividePiles .one [[r 1, r 3], [], [r 2]])
    let after ← play? book chosen (.chooseNumber .one 1)
    return chosen.cards == offered.cards &&
      [r 1, r 2, r 3].all (fun id =>
        (after.board.lookup id).any (fun o =>
          o.zone == .graveyard .one && (offered.board.lookup id).any (fun before =>
            o.card.position == before.card.position + 1)))) =
    some true := by decide +kernel

/-- CR 700.3a. The default exact partition can be overridden by the instruction.
The maximum counts distinct piles, including when one object is assigned twice. -/
theorem custom_membership_and_empty_piles :
    let offer : PileOffer := ⟨[r 1, r 2], 3, ⟨0, some 2⟩⟩
    offer.accepts [[r 1], [r 1], []] = true ∧
    offer.accepts [[r 1, r 1], [], []] = false ∧
    offer.accepts [[r 1], [r 1], [r 1]] = false := by decide

#guard (do
  let split ← revealPosition
  let reloaded ← (XMage.roundTripState split).toOption
  guard (split == reloaded)
  let chosen ← play? book reloaded (.dividePiles .two [[r 2], [r 1, r 3]])
  let reloaded ← (XMage.roundTripState chosen).toOption
  guard (chosen == reloaded)
  let final ← play? book reloaded (.chooseNumber .one 0)
  return final.library .one == [r 1, r 3, r 4]) == some true

end Qedh.Tests.PilesAndNumbers
