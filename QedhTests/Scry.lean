import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Scry
open Cards

set_option maxHeartbeats 1000000

private def r (i : Nat) : Ref := ⟨i,0⟩
private def card (face : Face Text) (p : Player) (place : Place) (position := 0) : Card Text :=
  {printed := face,owner := p,place,position}
private def spell (ops : List (Instruction [])) : Card Text := card
  {name := "Simultaneous scry",types := [.instant],abilities := [.text (.spell {instructions := ops})]} .one (.stack .one)
private def observer : Face Text := {
  name := "Watcher",types := [.enchantment],
  abilities := [.text (.triggered (.scries .everyone) {}),.text (.triggered (.reveals .everyone .any) {})]}
private def events (s : State Text) := s.waiting.filterMap fun a => match a.origin with | .trigger _ e _ => some e | _ => none
private def passes (p : Player) : List Move := [.act p .pass,.act p.opponent .pass]

/-- Each participant's amount is evaluated against the initial position,
using a local player operand. The spell has no targets. -/
private def perPlayer := Instruction.scry (slots := []) .eachPlayer (.lifeTotal (.target .boundPlayer))
private def start (ops : List (Instruction [])) : State Text := {
  active := .two, window := .priority .two, life := ⟨2,3⟩
  cards := [spell ops,card forest .one .library 0,card forest .one .library 1,card forest .one .library 2,
    card forest .two .library 0,card forest .two .library 1,card forest .two .library 2,
    card forest .two .library 3,card observer .one (.battlefield .one)]}

private def opened := replay book (start [perPlayer,.changeLife .controller 1]) (passes .two)
private def firstChoice := Move.chooseScry .two ⟨[r 6],[r 4,r 5]⟩

/-- CR 701.22a/c/d. Both players can inspect their cards at the outset.
The nonactive player cannot choose first. Neither library moves and neither
trigger fires until both choices have arrived. The spell then continues. -/
theorem simultaneous : (do
    let s ← opened
    guard (s.scryView? .one == some [r 1,r 2] && s.scryView? .two == some [r 4,r 5,r 6] &&
      Play.decision s book == .scry .two [r 4,r 5,r 6] && events s == [] &&
      (play? book s (.chooseScry .one ⟨[r 1],[r 2]⟩)).isNone)
    let waiting ← play? book s firstChoice
    guard (s.cards == waiting.cards && events waiting == [] && waiting.life.one == 2 &&
      waiting.scryView? .one == some [r 1,r 2] && Play.decision waiting book == .scry .one [r 1,r 2] &&
      (play? book waiting firstChoice).isNone && (play? book waiting (.act .one .pass)).isNone)
    let done ← play? book waiting (.chooseScry .one ⟨[],[r 2,r 1]⟩)
    return (done.library .one == [r 3,(r 2).next,(r 1).next] &&
      done.library .two == [(r 6).next,r 7,(r 4).next,(r 5).next] &&
      done.life.one == 3 && events done == [.scried .two 3 3 2,.scried .one 2 2 2] &&
      (done.scryView? .two).isNone)) = some true := by decide

theorem illegal_splits : (do
    let s ← opened
    let invalid : List LibrarySplit := [⟨[r 4],[r 5]⟩,⟨[r 4,r 5],[r 4]⟩,⟨[r 7],[r 4,r 5]⟩,
      ⟨[r 4,r 5],[(r 6).next]⟩,⟨[r 1,r 5],[r 6]⟩]
    return invalid.all (fun choice => (play? book s (.chooseScry .two choice)).isNone)) = some true := by decide

/-- CR 701.22b/d. A positive scry of an empty library still triggers while
scry zero produces no event, even when a triggered ability is listening. -/
theorem zero_and_short : (do
    let s : State Text := {cards := [spell [.scry .eachPlayer (.constant 0),.scry .eachPlayer (.constant 5)],
      card forest .two .library,card observer .one (.battlefield .one)]}
    let prompt ← replay book s (passes .one)
    guard (Play.decision prompt book == .scry .two [r 1] && prompt.scryView? .one == some [] &&
      (events prompt).isEmpty)
    let done ← play? book prompt (.chooseScry .two ⟨[],[r 1]⟩)
    let empty : State Text := {cards := [spell [.scry .eachPlayer (.constant 5)],card observer .one (.battlefield .one)]}
    let bothEmpty ← replay book empty (passes .one)
    return (events done,done.library .two,events bothEmpty,bothEmpty.resolutionPrompt.isNone)) =
    some ([.scried .one 5 0 0,.scried .two 5 1 1],[r 1],[.scried .one 5 0 0,.scried .two 5 0 0],true) := by decide

/-- Only players with a positive amount participate. A scry never grants its
private inspection to another player, including one with a zero instruction. -/
theorem mixed_amounts : (do
    let op := Instruction.scry (slots := []) .eachPlayer (.countControlled (.target .boundPlayer) (.hasType .enchantment))
    let s ← replay book (start [op]) (passes .two)
    guard (s.scryView? .two == none && s.scryView? .one == some [r 1])
    let done ← play? book s (.chooseScry .one ⟨[r 1],[]⟩)
    return events done) = some [.scried .one 1 1 0] := by decide

/-- CR 608.2e. A second instruction takes a new simultaneous look only
after the first action commits. The first action's triggers remain waiting. -/
theorem sequential_instructions : (do
    let op := Instruction.scry (slots := []) .eachPlayer (.constant 1)
    let s ← replay book (start [op,op]) (passes .two ++
      [.chooseScry .two ⟨[],[r 4]⟩,.chooseScry .one ⟨[],[r 1]⟩])
    guard (s.scryView? .one == some [r 2] && s.scryView? .two == some [r 5] &&
      events s == [.scried .two 1 1 1,.scried .one 1 1 1])
    let done ← replay book s [.chooseScry .two ⟨[r 5],[]⟩,.chooseScry .one ⟨[r 2],[]⟩]
    return (events done,done.stack.length)) =
    some ([.scried .two 1 1 1,.scried .one 1 1 1,.scried .two 1 1 0,.scried .one 1 1 0],0) := by decide

#guard (do
  let s ← opened
  let waiting ← play? book s firstChoice
  let loaded ← (XMage.roundTripState waiting).toOption
  return waiting == loaded && (play? book loaded (.chooseScry .one ⟨[],[r 1,r 2]⟩)).isSome) == some true

end Qedh.Tests.Scry
