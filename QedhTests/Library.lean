import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Library
open Cards

private def r (i : Nat) : Ref := ⟨i,0⟩
private def card (face : Face Text) (p : Player) (place : Place) (position := 0) : Card Text :=
  {printed := face, owner := p, place, position}
private def spell (ops : List (Instruction [])) (p := Player.one) : Card Text :=
  card {name := "Library spell", types := [.instant], abilities := [.text (.spell {instructions := ops})]} p (.stack p)
private def passes (p := Player.one) : List Move := [.act p .pass,.act p.opponent .pass]
private def libraryState : State Text := {cards := [
  spell [.shuffleLibrary .controller .controller, .changeLife .controller 1],
  card forest .one .library 7, card grizzlyBears .one .library 2, card forest .one .library 5,
  card widespreadPanic .two (.battlefield .two), card grizzlyBears .one .hand, card forest .one .hand]}
private def pending := replay book libraryState passes

/-- The library may briefly contain a token before the next state-based
action. The public card count also excludes ceased objects and other zones. -/
theorem count_cards :
    let token := {card forest .one .library with kind := .token}
    let ceased := {card forest .one .library with ceased := true}
    let during := {libraryState with cards := libraryState.cards ++ [token,ceased,card forest .two .library]}
    during.librarySize .one = 3 ∧ during.librarySize .two = 1 := by decide

/-- The permutation is supplied by the referee, then the printed trigger
gives the shuffling player a separate hand choice. Both survive resolution. -/
theorem shuffle_and_panic : (do
    let asking ← pending
    guard (Play.decision asking book == .shuffleOutcome .one && asking.waiting.isEmpty &&
      asking.library .one == [r 2,r 3,r 1] && asking.life.one == 20 &&
      (play? book asking (.orderLibrary .one [r 1,r 2,r 3])).isNone &&
      (play? book asking (.shuffleOutcome [r 1,r 2,r 2])).isNone &&
      (play? book asking (.shuffleOutcome [r 1,r 2,(r 3).next])).isNone)
    let shuffled ← play? book asking (.shuffleOutcome [r 1,r 2,r 3])
    let [a] := shuffled.waiting | none
    guard (a.controller == .two && a.origin == .trigger (.shuffles .everyone .everyone true true)
      (.libraryShuffled ⟨.one,.one,.spell (r 0),.one⟩) && shuffled.life.one == 21 &&
      shuffled.topOfLibrary? .one == some (r 1) && shuffled.librarySize .two == 0)
    let choice ← replay book shuffled ([.stackTriggers .two [.plain a.id []]] ++ passes)
    guard (Play.decision choice book == .selectObject .one [r 5,r 6])
    let done ← play? book choice (.selectObject .one (r 6))
    return (done.library .one, done.librarySize .one)) =
    some ([(r 6).next,r 1,r 2,r 3],4) := by decide

private def placements : State Text := {
  active := .two, window := .priority .two
  cards := [spell [.putInLibrary (.permanents (.hasType .creature)) (.belowTop (.constant 1)),
    .changeLife .controller 2] .two,
    card grizzlyBears .one (.battlefield .two), card grizzlyBears .one (.battlefield .one),
    card grizzlyBears .two (.battlefield .one), card grizzlyBears .two (.battlefield .two),
    card forest .one .library 2, card forest .one .library 10, card forest .two .library]}

/-- Both owners choose in turn order, including for stolen permanents. All
four stay on the battlefield until the second owner has chosen. -/
theorem simultaneous_order : (do
    let first ← replay book placements (passes .two)
    guard (Play.decision first book == .orderLibrary .two [r 3,r 4] &&
      (play? book first (.orderLibrary .one [r 1,r 2])).isNone &&
      (play? book first (.orderLibrary .two [r 3,r 1])).isNone)
    let second ← play? book first (.orderLibrary .two [r 4,r 3])
    guard (Play.decision second book == .orderLibrary .one [r 1,r 2] &&
      (second.board.inZone .battlefield).length == 4 && second.life.two == 20)
    let done ← play? book second (.orderLibrary .one [r 2,r 1])
    return (done.library .one,done.library .two,done.life.two)) =
    some ([r 5,(r 2).next,(r 1).next,r 6],[r 7,(r 4).next,(r 3).next],22) := by decide +kernel

/-- Searched cards retain their positions through the shuffle, then move
to the specified depth. Moving within the library preserves their generation. -/
theorem held_and_placed : (do
    let found := ObjectSelection.cardsIn (slots := []) .library .controller (.ref (r 3))
    let s := {libraryState with cards := libraryState.cards.set 0 (spell [
      .shuffleLibrary .controller .controller (.exceptFound found), .putInLibrary found (.belowTop (.constant 30))])}
    let asking ← replay book s passes
    guard (asking.library .one == [r 2,r 3,r 1] && (play? book asking (.shuffleOutcome [r 3,r 1,r 2])).isNone)
    let done ← play? book asking (.shuffleOutcome [r 1,r 3,r 2])
    return (done.library .one,done.waiting.length)) = some ([r 1,r 2,r 3],1) := by decide

private def shuffleSubject : Face Text := {
  name := "Shuffle source", types := [.artifact]
  abilities := [.text (.activated {} {instructions := [.shuffleLibrary .controller .controller (.shuffleIn .source)]})]}
private def goneSource (library : List (Card Text)) := do
  let s : State Text := {cards := [card shuffleSubject .one (.battlefield .one),
    card widespreadPanic .one (.battlefield .one)] ++ library}
  let stack ← play? book s (.act .one (.activate (r 0) 0 []))
  replay book (stack.moveToTop (r 0) .exile) passes

/-- CR 701.24c–e. A stale specific object and an empty set each still
cause the shuffle. Empty and singleton libraries still fire the trigger. -/
theorem mandatory_occurrences : (do
    let empty ← goneSource []
    let single ← goneSource [card forest .one .library]
    let noCards := ObjectSelection.cardsIn (slots := []) .graveyard .controller
    let s : State Text := {cards := [spell [.shuffleLibrary .controller .controller (.shuffleIn noCards)],
      card widespreadPanic .one (.battlefield .one)]}
    let group ← replay book s passes
    return (empty.waiting.length,single.waiting.length,single.library .one,group.waiting.length,
      empty.resolutionPrompt.isNone && group.resolutionPrompt.isNone)) = some (1,1,[r 2],1,true) := by decide

/-- Shuffle an actual set into the library. Each arriving card is a new
object and must appear in the reported permutation. -/
theorem shuffled_in : (do
    let group := ObjectSelection.cardsIn (slots := []) .graveyard .controller
    let s : State Text := {cards := [spell [.shuffleLibrary .controller .controller (.shuffleIn group)],
      card grizzlyBears .one .graveyard, card forest .one .graveyard, card forest .one .library,
      card grizzlyBears .two .library]}
    let asking ← replay book s passes
    guard ((play? book asking (.shuffleOutcome [r 3])).isNone)
    let done ← play? book asking (.shuffleOutcome [(r 1).next,r 3,(r 2).next])
    return (done.library .one,done.library .two)) = some ([(r 1).next,r 3,(r 2).next],[r 4]) := by decide

/-- Two independently varying roles: a different player can own the library,
or another player's spell can make its owner shuffle it. -/
theorem cause_and_owner : (do
    let p := TargetSlot.player
    let run := fun (instructOwner : Bool) => do
      let body := AbilityBody.withTarget p fun target =>
        [.shuffleLibrary (if instructOwner then .target target else .controller) (.target target)]
      let f : Face Text := {name := "Targeted shuffle", types := [.instant], abilities := [.text (.spell body)]}
      let st : State Text := {cards := [card f .one (.stack .one [.player .two]),
        card widespreadPanic .two (.battlefield .two)]}
      replay book st passes
    let theirEffect ← run true
    let otherLibrary ← run false
    return (theirEffect.waiting.length,otherLibrary.waiting.length)) = some (0,0) := by decide

#guard (do
  let s ← pending
  let saved ← (XMage.roundTripState s).toOption
  let next ← play? book saved (.shuffleOutcome [r 1,r 2,r 3])
  let first ← replay book placements (passes .two)
  let choosing ← play? book first (.orderLibrary .two [r 4,r 3])
  return saved == s && (← (XMage.roundTripState next).toOption) == next &&
    (← (XMage.roundTripState choosing).toOption) == choosing) == some true

end Qedh.Tests.Library
