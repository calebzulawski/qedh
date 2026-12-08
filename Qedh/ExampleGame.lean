import Qedh.Decks
import Qedh.Game

namespace Qedh.ExampleGame
open Cards

/-- Reproducible shuffle witnesses. Every unlisted card follows in deck-slot order. -/
def opening (seven : List Nat) : List OpeningRound :=
  [⟨seven ++ (List.range 60).filter (!seven.contains ·), []⟩]

def initial : Option (State Text) :=
  startGame .one Decks.white Decks.green (opening [0,1,2,28,29,30,31]) (opening [0,1,2,3,28,29,32]) (book := book)

private def passes (p : Player) : List Move := [.act p .pass, .act p.opponent .pass]
private def land (p : Player) (slot generation : Nat) := Move.act p (.playLand ⟨slot, generation⟩)

/-- Slots 0–59 belong to white, 60–119 to green. The supplied spell begins in
the opening hand. Its battlefield incarnation has generation two. -/
private def cast (p : Player) (slot : Nat) (sources : List Nat) (targets : List Target := []) : Move :=
  let m := Mana.colored (if p == .one then .white else .green)
  .act p (.cast ⟨slot, 0⟩ targets) {
    taps := sources.map fun i => (⟨i, 1⟩, m)
    spent := List.replicate sources.length m }

private def finishTurn (p : Player) : List Move :=
  passes p ++ passes p ++ passes p ++ [.finishUntap] -- end of combat, second main, end, untap

private def quietCombat (p : Player) : List Move :=
  passes p ++ passes p ++ [.act p (.attack [])] ++ passes p ++ finishTurn p

private def combat (p : Player) (attackers : List Ref) (blocks : List Block)
    (hits : List Hit) (afterBlocks : List Move := []) : List Move :=
  passes p ++ passes p ++ [.act p (.attack attackers)] ++ passes p ++
  [.act p.opponent (.block blocks)] ++ afterBlocks ++ passes p ++ [.act p (.damage hits)]

private def fighter (slot : Nat) : Ref := ⟨slot, 2⟩

private def hitPlayer (slot : Nat) : Hit := ⟨fighter slot, .player .two, 2⟩

private def enterMain (p : Player) := passes p ++ passes p -- upkeep, draw

private def greenTurn (slot gen : Nat) (plays : List Move := []) :=
  enterMain .two ++ [land .two slot gen] ++ plays ++ quietCombat .two

private def lateAttack (turn : Nat) (lethal : Bool) :=
  enterMain .one ++ [land .one (turn - 1) 1] ++
  combat .one [fighter 30, fighter 31] [] [hitPlayer 30, hitPlayer 31] ++
  (if lethal then [Move.stateBased []] else passes .one ++ finishTurn .one)

/-- A complete witness from opening hands to lethal combat. Both players cast
creatures. One block trades creatures. Giant Growth saves the next blocker. -/
def moves : List Move := Id.run do
  let white1 := passes .one ++ [land .one 0 0, cast .one 28 [0]] ++ passes .one ++ quietCombat .one
  let white2 := enterMain .one ++ [land .one 1 0, cast .one 29 [0]] ++ passes .one ++
    combat .one [fighter 28] [] [hitPlayer 28] ++ passes .one ++ finishTurn .one
  let white3 := enterMain .one ++ [land .one 2 0, cast .one 30 [0]] ++ passes .one ++
    combat .one [fighter 28, fighter 29] [⟨fighter 88, fighter 28⟩]
      [⟨fighter 28, .object (fighter 88), 2⟩, hitPlayer 29] ++
    [.stateBased []] ++ passes .one ++ finishTurn .one
  let trick := [Move.act .one .pass, cast .two 92 [62] [.object (fighter 89)]] ++ passes .two
  let white4 := enterMain .one ++ [land .one 3 1, cast .one 31 [0]] ++ passes .one ++
    combat .one [fighter 29, fighter 30] [⟨fighter 89, fighter 29⟩]
      [⟨fighter 29, .object (fighter 89), 2⟩, hitPlayer 30] trick ++
    [.stateBased []] ++ passes .one ++ finishTurn .one
  return white1 ++ greenTurn 60 0 ++ white2 ++ greenTurn 61 0 ([cast .two 88 [60,61]] ++ passes .two) ++
    white3 ++ greenTurn 62 0 ([cast .two 89 [60,61]] ++ passes .two) ++ white4 ++ greenTurn 63 0 ++
    lateAttack 5 false ++ greenTurn 64 1 ++ lateAttack 6 false ++ greenTurn 65 1 ++
    lateAttack 7 false ++ greenTurn 66 1 ++ lateAttack 8 true

def result := initial.bind fun s => replay book s moves

end Qedh.ExampleGame
