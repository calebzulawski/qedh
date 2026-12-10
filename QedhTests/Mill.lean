import QedhTests.XMage.Snapshot
import Qedh.Play

namespace Qedh.Tests.Mill
open Cards

private def r (i : Nat) : Ref := ⟨i,0⟩
private def card (face : Face Text) (p : Player) (place : Place) (position := 0) : Card Text :=
  {printed := face, owner := p, place, position}

private def resolve (ops : List (Instruction [])) (cards : List (Card Text)) : Option (State Text) :=
  let spell := card {name := "Test spell", types := [.instant], abilities := [.text (.spell {instructions := ops})]}
    .one (.stack .one)
  replay book {cards := spell :: cards} [.act .one .pass, .act .two .pass]

private def gainTotal : Instruction [.objectsResult] :=
  .adjustLife .controller .gain (.groupQuantity .boundObjects .manaValue)

private def simultaneous :=
  resolve [.withMilled .eachPlayer (.constant 2) gainTotal, .changeLife .controller 1]
    [card forest .one .library, card grizzlyBears .one .library 1,
     card grizzlyBears .two .library, card forest .two .library 1,
     card {grizzlyBears with abilities := [.text (.triggered (.mills .everyone .oneOrMore) {})]} .one (.battlefield .one)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
/-- Both owners choose against the original libraries. Trigger occurrences retain the
library order even when the player chooses a different graveyard order. -/
theorem simultaneous_mill : (do
    let first ← simultaneous
    guard (Play.decision first == .orderGraveyard .one [r 1,r 2] &&
      (play? book first (.orderGraveyard .two [r 1,r 2])).isNone)
    let second ← play? book first (.orderGraveyard .one [r 2,r 1])
    guard (Play.decision second == .orderGraveyard .two [r 3,r 4] &&
      second.library .one == [r 1,r 2] && second.library .two == [r 3,r 4] && second.waiting.isEmpty && second.life.one == 20 &&
      (play? book second (.orderGraveyard .two [r 3,r 3])).isNone)
    let done ← play? book second (.orderGraveyard .two [r 4,r 3])
    let arrivals := done.waiting.map fun a => match a.origin with
      | .trigger _ event _ => event.publicArrivals
      | _ => []
    guard (arrivals.length == 2 && arrivals.contains [(r 1).next,(r 2).next] &&
      arrivals.contains [(r 3).next,(r 4).next])
    return (done.life.one,(done.board.inZone (.graveyard .two)).map Object.ref)) =
      some (25,[(r 4).next,(r 3).next]) := by decide +kernel

#guard simultaneous.any fun s => (XMage.roundTripState s).toOption == some s

private def millCost (n : Nat) : Instruction [] :=
  .ifPaysCost .controller .optional (.mill .controller n) (.changeLife .controller 3) (.changeLife .controller 1)

set_option maxRecDepth 8000 in
/-- A short library makes the optional cost unavailable. An instruction to mill
the same amount takes the available card. A valid cost resumes after ordering. -/
theorem cost_and_shortfall : (do
    let single := [card forest .one .library]
    let short ← resolve [millCost 2] single
    let forced ← resolve [.millCards .controller 2] single
    guard (short.life.one == 21 && short.librarySize .one == 1 && forced.librarySize .one == 0)
    let offer ← resolve [millCost 2,.changeLife .controller 2] (single ++ [card grizzlyBears .one .library 1])
    let refused ← play? book offer (.answerCost .one none)
    let order ← play? book offer (.answerCost .one (some {}))
    guard (order.life.one == 20 && order.librarySize .one == 2)
    let paid ← play? book order (.orderGraveyard .one [r 2,r 1])
    return (refused.life.one,refused.librarySize .one,paid.life.one,paid.librarySize .one)) =
      some (23,2,25,0) := by decide +kernel

private def replacement := card {grizzlyBears with abilities := [
  .text (.staticRules {millMultipliers := [(.opponents,2)]}),
  .exileInsteadOfGraveyard {owner := .opponents, object := .hasType .creature}]} .one (.battlefield .one)

private def chooseAfterMill := resolve [
    .withMilled (.opponentsOf .controller) (.constant 1)
      (.sequence (.withSelection (.bound .boundObjects) (.chooseOne .controller)
        (.returnToHand (.bound .boundObjects))) gainTotal)]
  [card grizzlyBears .two .library, card grizzlyBears .two .library 1, replacement]

set_option maxRecDepth 8000 in
/-- A one-card mill is doubled and redirected to exile. Either new incarnation
can be chosen. The sum still uses both cards after the chosen card moves again. -/
theorem replaced_mill_result : (do
    let asking ← chooseAfterMill
    guard (Play.decision asking == .selectObject .one [(r 1).next,(r 2).next] &&
      (play? book asking (.selectObject .one (r 1))).isNone)
    let a ← play? book asking (.selectObject .one (r 1).next)
    let b ← play? book asking (.selectObject .one (r 2).next)
    return (a.life.one,b.life.one,(a.board.inZone .exile).map Object.ref,(b.board.inZone .exile).map Object.ref)) =
      some (24,24,[(r 2).next],[(r 1).next]) := by decide +kernel

end Qedh.Tests.Mill
