import Qedh.Play
import Qedh.Cards
import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Draw
open Cards

private def stored (face : Face Text) (owner : Player) (place : Place) (pos := 0) : Card Text :=
  {printed := face, owner, place, position := pos}

private def library (p : Player) (n : Nat) := (List.range n).map (stored forest p .library ·)
private def enchant (p : Player) (rules : StaticRules) := stored
  {name := "Draw rule", types := [.enchantment], abilities := [.text (.staticRules rules)]} p (.battlefield p)
private def doubled : DrawReplacement := {instead := [.draw [.drawer] 2]}
private def winEmpty : DrawReplacement := {when_ := .emptyLibrary, instead := [.win .drawer]}
private def scrivener : DrawReplacement := {when_ := .emptyHand, instead := [.draw [.drawer] 2,.loseLife .drawer 1]}
private def limit (p : Player) (n : Nat) := enchant p {drawLimits := [(.controller,n)]}
private def watcher := stored {
  name := "Draw observer", types := [.enchantment],
  abilities := [.text (.triggered (.draws .everyone) {instructions := []})]} .one (.battlefield .one)
private def events (s : State Text) := s.waiting.filterMap fun a => match a.origin with
  | .trigger _ event _ => some event | _ => none
private def spell (body : AbilityBody) (targets : List Target := []) := stored
  {name := "Draw spell",types := [.instant],abilities := [.text (.spell body)]} .one (.stack .one targets)
private def resolve (s : State Text) := do
  let first ← play? book s (.act .one .pass)
  play? book first (.act .two .pass)
private def rid (slot : Nat) : DrawRuleId := ⟨⟨slot,0⟩,0,0⟩

theorem separated_draws :
    let s : State Text := {active := .two, cards := [watcher] ++ library .one 2 ++ library .two 2}
    let t := drawFor book s [.one,.two] 2
    events t = [.cardDrawn .two ⟨3,1⟩ 1,.cardDrawn .two ⟨4,1⟩ 2,
      .cardDrawn .one ⟨1,1⟩ 1,.cardDrawn .one ⟨2,1⟩ 2] ∧
      t.drawsThisTurn = .both 2 ∧ t.failedDraw = .both false := by decide +kernel

theorem non_draw :
    let s : State Text := {cards := [watcher,enchant .one {drawReplacements := [doubled]},limit .one 0] ++ library .one 1}
    let moved := s.putTopIntoHand .one
    moved.topOfLibrary? .one = none ∧ (moved.cards[3]?).map Card.place = some .hand ∧
      moved.drawsThisTurn = .both 0 ∧ moved.waiting = [] ∧ moved.putTopIntoHand .one = moved := by decide

theorem turn_allowance :
    let s : State Text := {cards := library .one 4}
    let one := s.draw .one book
    let restricted := {one with cards := one.cards ++ [limit .one 1]}
    let next := enterUntap restricted .two 2
    drawFor book restricted [.one] 2 = restricted ∧ next.drawsThisTurn = .both 0 ∧
      (drawFor book next [.one] 3).drawsThisTurn.one = 1 := by decide

theorem draw_cost :
    let pay := BoundCost.draw .two 2
    let s : State Text := {cards := [limit .two 1] ++ library .two 2}
    pay.payFixed? book s .one = none ∧
      (drawFor book s [.two] 2).drawsThisTurn.two = 1 := by decide

private def optional (n : Nat) := spell (AbilityBody.withTarget .player fun recipient =>
  [.mayDraw .controller (.target recipient) n]) [.player .two]

theorem optional_draw : (do
    let prompt ← resolve {cards := [optional 1]}
    guard ((play? book prompt (.answerCost .two (some {}))).isNone)
    let declined ← play? book prompt (.answerCost .one none)
    let accepted ← play? book prompt (.answerCost .one (some {}))
    let ended ← play? book accepted (.stateBased [])
    return (declined.failedDraw.two,accepted.failedDraw.two,accepted.outcome,ended.outcome))
      = some (false,true,none,some (.winner .one)) := by decide

theorem prohibited_offer :
    let s : State Text := {cards := [optional 2, limit .two 1] ++ library .two 3}
    (resolve s).any (fun t => t.resolutionPrompt.isNone && t.drawsThisTurn.two == 0 && t.stack.isEmpty) := by decide

theorem replacement_before_failure :
    let s : State Text := {cards := [enchant .one {drawReplacements := [winEmpty]}]}
    let blocked := {s with cards := s.cards ++ [limit .one 0]}
    (s.draw .one book).outcome = some (.winner .one) ∧ (s.draw .one book).failedDraw.one = false ∧
      blocked.draw .one book = blocked := by decide

theorem complete_replacement :
    let s : State Text := {cards := [enchant .one {drawReplacements := [scrivener]}] ++ library .one 4}
    let t := drawFor book s [.one] 2
    t.life.one = 19 ∧ t.drawsThisTurn.one = 3 ∧ (t.baseBoard.inZone (.library .one)).length = 1 := by decide

theorem original_card_only :
    let s : State Text := {cards := library .one 2}
    let discard := drawFor book s [.one] 1 .discardThatCard
    let r := {s with cards := s.cards ++ [enchant .one {drawReplacements := [doubled]}]}
    let replaced := drawFor book r [.one] 1 .discardThatCard
    (discard.cards[0]?).map Card.place = some .graveyard ∧ discard.drawsThisTurn.one = 1 ∧
      (replaced.baseBoard.inZone (.hand .one)).length = 2 ∧ (replaced.baseBoard.inZone (.graveyard .one)).isEmpty := by decide

private def twoRules := [enchant .one {drawReplacements := [doubled]},
  enchant .one {drawReplacements := [{instead := [.putTopIntoHand .drawer]}]}]

theorem spell_replacement_choice : (do
    let cast := spell {instructions := [.drawCards .controller 1,.changeLife .controller 3]}
    let prompt ← resolve {cards := twoRules ++ [cast] ++ library .one 3}
    guard (Play.decision prompt == .chooseDrawReplacement .one [rid 0,rid 1] &&
      prompt.life.one == 20 && (play? book prompt (.chooseDrawReplacement .two (rid 0))).isNone)
    let a ← play? book prompt (.chooseDrawReplacement .one (rid 0))
    let b ← play? book prompt (.chooseDrawReplacement .one (rid 1))
    guard (a.stack.isEmpty && b.stack.isEmpty && a.drawsThisTurn.one == 0 && b.drawsThisTurn.one == 0)
    return ((a.baseBoard.inZone (.hand .one)).length,(b.baseBoard.inZone (.hand .one)).length,a.life.one,b.life.one))
      = some (2,1,23,23) := by decide

theorem turn_replacement_choice : (do
    let s : State Text := {cards := twoRules ++ library .one 2, turn := 3, step := .upkeep}
    let first ← play? book s (.act .one .pass)
    let prompt ← play? book first (.act .two .pass)
    guard (prompt.step == .draw && Play.decision prompt == .chooseDrawReplacement .one [rid 0,rid 1] &&
      (play? book prompt (.act .one .pass)).isNone)
    let next ← play? book prompt (.chooseDrawReplacement .one (rid 1))
    return (next.window,next.drawChoice.isNone,(next.baseBoard.inZone (.hand .one)).length))
      = some (.priority .one,true,1) := by decide

theorem optional_reveal : (do
    let observer := stored {
      name := "Reveal observer", types := [.creature], stats := some ⟨1,1⟩,
      abilities := [.text (.triggered (.reveals .everyone (.hasType .land)) {})]} .two (.battlefield .two)
    let cast := spell {instructions := [.drawWithFollowUp .controller .mayReveal,.changeLife .controller 1]}
    let prompt ← resolve {cards := [cast,observer] ++ library .one 1}
    guard (Play.decision prompt == .revealDraw .one && prompt.life.one == 20 &&
      (prompt.drawPreview? .one).any (·.values.face.name == "Forest") && (prompt.drawPreview? .two).isNone &&
      (play? book prompt (.chooseDrawReveal .two true)).isNone)
    let revealed ← play? book prompt (.chooseDrawReveal .one true)
    let kept ← play? book prompt (.chooseDrawReveal .one false)
    return (events revealed,events kept,revealed.life.one,kept.life.one))
      = some ([.revealed .one ⟨2,1⟩],[],21,21) := by decide

theorem fresh_draw_rules :
    let handRule : Card Text := stored {
      name := "Hand replacement", types := [.creature],
      abilities := [.text (.scoped (.only [.hand]) (.staticRules {drawReplacements := [doubled]}))]} .one .library
    let s : State Text := {cards := [handRule] ++ (library .one 2).map fun c => {c with position := c.position + 1}}
    (drawFor book s [.one] 2).drawsThisTurn.one = 3 := by decide

theorem acquired_replacement : (do
    let firstCard := stored {
      name := "Hand replacement", types := [.creature],
      abilities := [.text (.scoped (.only [.hand]) (.staticRules {
        drawReplacements := [{instead := [.putTopIntoHand .drawer]}]}))]} .one .library
    let cast := spell {instructions := [.drawCards .controller 1]}
    let s : State Text := {cards := [enchant .one {drawReplacements := [doubled]},cast,
      firstCard,stored forest .one .library 1]}
    let prompt ← resolve s
    let newId : DrawRuleId := ⟨⟨2,1⟩,0,0⟩
    guard (Play.decision prompt == .chooseDrawReplacement .one [newId] &&
      (play? book prompt (.chooseDrawReplacement .one (rid 0))).isNone)
    let next ← play? book prompt (.chooseDrawReplacement .one newId)
    return (next.drawsThisTurn.one,(next.baseBoard.inZone (.hand .one)).length,next.stack.isEmpty)) =
      some (1,2,true) := by decide

theorem group_before_individual :
    let share := enchant .two {drawReplacements := [
      {affects := .opponents, event := .multiple 2, instead := [.draw [.drawer,.controller] 1]}]}
    let permanents := [share,enchant .one {drawReplacements := [doubled]}]
    let s : State Text := {cards := permanents ++ library .one 6 ++ library .two 2}
    (drawFor book s [.one] 3).drawsThisTurn = ⟨2,1⟩ ∧
      (drawFor book s [.one] 1).drawsThisTurn = ⟨1,1⟩ := by decide

-- A saved unresolved choice contains its originating rules and the continuation.
#guard (do
  let cast := spell {instructions := [.drawCards .controller 2,.changeLife .controller 1]}
  let prompt ← resolve {cards := twoRules ++ [cast] ++ library .one 4}
  let saved ← (Lean.fromJson? (α := State Text) (Lean.toJson prompt)).toOption
  let next ← play? book saved (.chooseDrawReplacement .one (rid 0))
  return saved == prompt && (Play.decision next == .chooseDrawReplacement .one [rid 0,rid 1])) == some true

theorem team_draw_order :
    let seats : Seating Nat := ⟨⟨1,some 0⟩,⟨2,some 0⟩,[⟨3,some 1⟩,⟨4,some 1⟩],by decide⟩
    let who := [1,2,3,4]
    seats.teamDrawOrder? 4 who [[4,3],[2,1]] = some [4,3,2,1] ∧
      seats.teamDrawOrder? 4 who [[1,2],[3,4]] = none ∧ seats.teamDrawOrder? 4 who [[3,3],[2,1]] = none := by decide

end Qedh.Tests.Draw
