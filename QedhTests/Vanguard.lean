import QedhTests.XMage.Snapshot
import Qedh.Rules.CR103Mulligans

namespace Qedh.Tests.Vanguard
open Cards

private def avatar (hand life : Int) : Face Text :=
  {name := "Avatar", types := [.vanguard], handModifier := some hand, lifeModifier := some life}

private def faces : PerPlayer (Face Text) := ⟨avatar 2 (-3),avatar (-1) 0⟩
private def deck : List (Face Text) := List.replicate 40 forest
private def format : MatchFormat Text := .limited (.both deck)
private def decks : PerPlayer (RegisteredDeck Text) := .both ⟨deck,[]⟩
private def initial : OpeningRound := ⟨List.range 40,[]⟩
private def openingRules : Rulebook Text := {book with oracleCardFaces := []}

theorem printed_modifiers :
    let p : CardPrinting Text := {oracle := faces.one,fields := [⟨.handModifier,"+2",.lowerLeft⟩,
      ⟨.lifeModifier,"-3",.lowerRight⟩,⟨.legalText,"other",.lowerRight⟩]}
    p.handModifierFields = ["+2"] ∧ p.lifeModifierFields = ["-3"] ∧
    [2,-3,0].map signedDecimal = ["+2","-3","0"] ∧
    faces.one.vanguardModifiers? = some ⟨2,-3⟩ ∧
    (OpeningRules.forVanguards? ⟨faces.one,forest⟩).isNone ∧
    ({faces.one with lifeModifier := none}).vanguardModifiers?.isNone := by decide

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
-- CR 902.4–5a. Draw nine on every redraw, bottom three, and keep six. The other seat keeps its original six.
theorem three_mulligans : (do
    let m ← Mulligans.beginVanguard? .one (.both 40) (.both initial) faces
    let m ← m.step? (.declare .one .mulligan)
    let m ← m.step? (.declare .two .keep)
    let m ← m.step? (.redraw [(.one,{initial with bottom := [8]})])
    let m ← m.step? (.declare .one .mulligan)
    let m ← m.step? (.redraw [(.one,{initial with bottom := [7,8]})])
    let m ← m.step? (.declare .one .mulligan)
    let m ← m.step? (.redraw [(.one,{initial with bottom := [6,7,8]})])
    let m ← m.step? (.declare .one .keep)
    let s ← m.startGame? format decks (book := openingRules)
    let a ← s.board.lookup ⟨80,0⟩
    let b ← s.board.lookup ⟨81,0⟩
    guard (a.zone == .command && b.zone == .command && a.values.controller == some .one && b.values.controller == some .two)
    guard (a.card.printed == faces.one && b.card.printed == faces.two)
    guard (s.moveToTop a.ref .graveyard == s && s.moveToTop b.ref (.battlefield .one) == s)
    return (s.life,(s.board.handCards .one).length,(s.board.handCards .two).length,
      s.board.maximumHandSize book .one (s.baseMaximumHandSize .one),
      s.board.maximumHandSize book .two (s.baseMaximumHandSize .two))) =
      some (⟨17,20⟩,6,6,some 9,some 6) := by decide

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
-- CR 902.5b. Choose exactly two of eight cards. Seven would be the wrong limit in both checks.
theorem cleanup_with_vanguard : (do
    let s ← startRegisteredGame .two format decks (.both [initial]) (book := openingRules) (vanguards := some faces)
    guard ((s.board.handCards .one).length == 9 && (s.board.handCards .two).length == 6)
    let s := {(s.draw .two book).draw .two book with step := .endStep}
    let cleanup := advanceStep s book
    guard (cleanup.step == .cleanup && cleanup.window == .turnAction)
    let a := Ref.mk 40 0
    let b := Ref.mk 41 0
    guard (!(isLegal book cleanup .two (.discard [a])) && !(isLegal book cleanup .two (.discard [a,a])))
    let done ← play? book cleanup (.act .two (.discard [a,b]))
    return ((done.board.handCards .two).length, (done.board.inZone (.graveyard .two)).length,done.active)) =
      some (6,2,.one) := by decide +kernel

private def handRule (who : RelativePlayers) (change : HandSizeChange) : Ability Text :=
  .text (.staticRules {handSizeChanges := [(who,change)]})

theorem derived_hand_size :
    let stone := {forest with abilities := [handRule .controller (.add 2),
      handRule .opponents (.add (-10)),handRule .opponents (.add 5)]}
    let endless := {forest with abilities := [handRule .controller .unlimited]}
    let cards : List (Card Text) := [{printed := stone, owner := .two,place := .battlefield .one},
      {printed := endless,owner := .two,place := .hand}]
    let s : State Text := {cards}
    s.board.maximumHandSize book .one = some 9 ∧ s.board.maximumHandSize book .two = some 2 ∧
    (s.moveToTop ⟨1,0⟩ (.battlefield .two)).board.maximumHandSize book .two = none ∧
    (s.moveToTop ⟨0,0⟩ .graveyard).board.maximumHandSize book .one = some 7 := by decide

private def limitSource (change : HandSizeChange) (time : Nat) : Card Text :=
  {printed := {forest with abilities := [handRule .controller change]}, owner := .one,
   place := .battlefield .one, objectTimestamp := time}

/-- Reversing source slots does not reverse the effects. Only the active
player discards, and the exact limit is checked before opening the next turn. -/
theorem cleanup_at_exact_limit : (do
    let finite := limitSource (.set 2) 3
    let unlimited := limitSource .unlimited 1
    let hand : Card Text := {printed := forest, owner := .one, place := .hand}
    let s : State Text := {
      step := .endStep
      cards := [finite,unlimited,limitSource (.add 1) 4] ++ List.replicate 5 hand ++
        List.replicate 8 {hand with owner := .two}}
    guard (s.board.maximumHandSize book .one == some 3 &&
      ({s with cards := [unlimited,finite,limitSource (.add 1) 4]} : State Text).board.maximumHandSize book .one == some 3 &&
      ({s with cards := [finite,limitSource .unlimited 5]} : State Text).board.maximumHandSize book .one == none)
    let cleanup ← replay book s [.act .one .pass,.act .two .pass]
    guard (Play.decision cleanup book == .discard .one &&
      (play? book cleanup (.act .one (.discard [⟨3,0⟩]))).isNone &&
      (play? book cleanup (.act .two (.discard [⟨8,0⟩,⟨9,0⟩]))).isNone)
    let done ← play? book cleanup (.act .one (.discard [⟨3,0⟩,⟨4,0⟩]))
    return ((done.board.handCards .one).length, (done.board.handCards .two).length,
      (done.board.inZone (.graveyard .one)).length, done.stack.isEmpty, done.active)) =
    some (3,8,2,true,.two) := by decide +kernel

/-- A later grant on the oldest permanent overrides a newer printed limit.
Removing the grant restores that limit. All modifiers on the same ability
keep their written order. -/
theorem granted_hand_limit :
    let source : Card Text := {printed := forest, owner := .one, place := .battlefield .one, objectTimestamp := 1}
    let grant : Effect Text := {
      layer := .ability, timestamp := 8, selector := .ref ⟨0,0⟩
      change := .grantAbilities [.text (.staticRules {handSizeChanges := [
        (.controller,.set 4),(.controller,.add (-8)),(.controller,.add 6)]})]}
    let s : State Text := {cards := [source,limitSource .unlimited 5]}
    s.board.maximumHandSize book .one = none ∧
      ({s with effects := [grant]} : State Text).board.maximumHandSize book .one = some 2 ∧
      ({s with effects := [{grant with timestamp := 2}]} : State Text).board.maximumHandSize book .one = none := by
  decide +kernel

open Lean in
#guard (fromJson? (α := Ability String) (json% {named: {key: "hand limit"}})).toOption ==
  some (.named "hand limit")

open Lean in
#guard (fromJson? (α := Ability String) (toJson (Ability.named "hand limit" (some 8)))).toOption ==
  some (.named "hand limit" (some 8))

theorem command_abilities : (do
    let source := {faces.two with abilities := [handRule .controller (.add 1),
      .text (.triggered (.begins .controller (.step .upkeep)) {}),
      .text (.activated {} {})]}
    let s : State Text := {cards := [{printed := source,owner := .two,place := .command}]}
    let begun := beginTurn s .two 1 book
    guard (begun.waiting.map AbilityInstance.controller == [.two] &&
      begun.board.maximumHandSize book .two == some 7 && !spellType source && !source.mainDeckEligible)
    let ready : State Text := {s with active := .two, window := .priority .two}
    let used ← play? book ready (.act .two (.activate ⟨0,0⟩ 2 []))
    return used.stack.map StackObject.controller) = some [.two] := by decide

end Qedh.Tests.Vanguard
