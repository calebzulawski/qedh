import Qedh.ExampleGame

namespace Qedh.Tests.BasicPlay
open Cards

private def r (n : Nat) : Ref := ⟨n, 0⟩
private def fighter (p : Player) (ks : List Keyword := []) : Card Text :=
  { printed := { grizzlyBears with abilities := ks.map Ability.keyword }, owner := p, place := .battlefield p,
    controlledSinceTurnBegan := some p }

-- A complete constructed game is replayed through the public checker.
#guard ExampleGame.result.any fun s =>
  s.outcome == some (.winner .one) && s.life .two == -2 && s.turn == 15 && s.cards.length == 120

-- Permutations name physical deck slots. Bottom choices must be in the current seven.
example : ¬ (OpeningRound.mk [0, 0] []).Valid 2 0 := by decide
example : ¬ (OpeningRound.mk (List.range 60) [7]).Valid 60 1 := by decide
example : ¬ (OpeningRound.mk (List.range 60) [0, 0]).Valid 60 2 := by decide
example : ¬ Constructed (List.replicate 59 forest) := by decide
example : ¬ Constructed (List.replicate 55 forest ++ List.replicate 5 grizzlyBears) := by decide
private def mulligan := openingCards .one Decks.green [⟨List.range 60, []⟩, ⟨List.range 60, [2]⟩]
#guard mulligan.any fun cs =>
  (cs.filter (·.place == .hand)).length == 6 && cs[2]?.any (·.position == 53)

private def attackers : State Text where
  cards := [fighter .one, fighter .one [.vigilance], fighter .two, fighter .two [.reach]]
  window := .turnAction
  step := .attackers

example : Legal book attackers .one (.attack [r 0, r 1]) := by decide
example : ¬ Legal book attackers .two (.attack []) := by decide
example : ¬ Legal book attackers .one (.attack [r 0, r 0]) := by decide
example : ¬ Legal book attackers .one (.attack [r 2]) := by decide
example : ¬ Legal book { attackers with window := .priority .one } .one (.attack []) := by decide
example : ¬ Legal book { attackers with cards := [{ fighter .one with tapped := true }] }
    .one (.attack [r 0]) := by decide
example : ¬ Legal book { attackers with cards := [{ fighter .one with controlledSinceTurnBegan := none }] }
    .one (.attack [r 0]) := by decide
example : Legal book { attackers with cards := [{ fighter .one [.haste] with controlledSinceTurnBegan := none }] }
    .one (.attack [r 0]) := by decide
example : ¬ Legal book { attackers with cards := [fighter .one [.defender]] } .one (.attack [r 0]) := by decide
example : (play? book attackers (.act .one (.attack [r 0, r 1]))).map (fun s => s.cards.map Card.tapped) =
    some [true, false, false, false] := by decide

private def blockers := { attackers with
  cards := [fighter .one [.flying], fighter .one, fighter .two, fighter .two [.reach]]
  step := .blockers, attackers := [r 0, r 1] }

example : ¬ Legal book blockers .two (.block [⟨r 2, r 0⟩]) := by decide
example : Legal book blockers .two (.block [⟨r 3, r 0⟩]) := by decide
example : Legal book blockers .two (.block [⟨r 2, r 1⟩, ⟨r 3, r 1⟩]) := by decide
example : ¬ Legal book blockers .two (.block [⟨r 3, r 0⟩, ⟨r 3, r 1⟩]) := by decide

private def damage := { blockers with step := .damage, attackers := [r 1], blocks := [⟨r 2,r 1⟩, ⟨r 3,r 1⟩] }
private def splitHits : List Hit := [⟨r 1, .object (r 2), 1⟩, ⟨r 1, .object (r 3), 1⟩]

example : Legal book damage .one (.damage splitHits) := by decide
example : ¬ Legal book damage .one (.damage [⟨r 1, .player .two, 2⟩]) := by decide
example : ¬ Legal book damage .one (.damage [⟨r 1, .object (r 2), 3⟩]) := by decide
example : (dealCombat damage splitHits).cards.map Card.damage = [0,4,1,1] := by decide
private def departed := { damage with cards := damage.cards.take 2 }
example : Legal book departed .one (.damage []) := by decide
example : ¬ Legal book departed .one (.damage [⟨r 1, .player .two, 2⟩]) := by decide

private def trampler : State Text := { damage with
  cards := [fighter .one, { fighter .one [.trample] with printed.stats := some ⟨6, 6⟩ },
    fighter .two, fighter .two] }

example : Legal book trampler .one (.damage
    [⟨r 1, .object (r 2), 2⟩, ⟨r 1, .object (r 3), 2⟩, ⟨r 1, .player .two, 2⟩]) := by decide
example : ¬ Legal book trampler .one (.damage
    [⟨r 1, .object (r 2), 4⟩, ⟨r 1, .player .two, 2⟩]) := by decide
example : Legal book { blockers with cards := [fighter .one, fighter .one,
    { fighter .two with controlledSinceTurnBegan := none }] } .two (.block [⟨r 2, r 1⟩]) := by decide

-- First player skips draw, pools empty at step boundaries, lands untap on their controller's turn.
private def upkeep : State Text := { cards := [], step := .upkeep, mana := .both [.colorless] }
example : (advanceStep upkeep).step = .precombatMain ∧ (advanceStep upkeep).mana .one = [] := by decide
private def emptyDraw := advanceStep { upkeep with turn := 2 }
example : pending emptyDraw = [.lose .one] := by decide
example : (stateBasedRound emptyDraw []).bind State.outcome = some (.winner .two) := by decide
example : (beginTurn { attackers with cards := attackers.cards.map fun c => { c with tapped := true } }
    .two 2).cards.map Card.tapped = [true,true,false,false] := by decide

-- After two passes only the top spell resolves. An illegal target expires with its generation.
private def stacked : State Text := {
  cards := [{ fighter .one with printed := giantGrowth, place := .stack .one [.object (r 2)] },
    { fighter .two with place := .stack .two, position := 1 }, fighter .one]
  passed := true, window := .priority .two }
example : (passPriority book stacked .two).cards.map Card.place =
    [.graveyard, .stack .two, .battlefield .one] := by decide
example : (passPriority book stacked .two).effects.length = 1 := by decide
example : (passPriority book (stacked.edit (r 0) fun c => { c with place := .stack .one [.object ⟨2, 1⟩] }) .two).effects.length = 0 :=
  by decide

private def hand : State Text := {
  cards := [{ fighter .one with place := .hand },
    { printed := forest, owner := .one, place := .battlefield .one },
    { printed := forest, owner := .one, place := .battlefield .one }] }
private def green := Mana.colored .green
private def buy (sources : List Nat) (spent : List Mana) : Move :=
  .act .one (.cast (r 0) []) { taps := sources.map fun i => (r i, green), spent }

example : (play? book hand (buy [1,1] [green,green])).isNone := by decide
example : (play? book hand (buy [1,2] [green])).isNone := by decide
example : (play? book hand (buy [1,2] [green,.colorless])).isNone := by decide
example : (play? book hand (buy [1,2] [green,green])).isSome := by decide

private def cleanup : State Text := {
  cards := List.replicate 9 { fighter .one with place := .hand },
  step := .cleanup, window := .turnAction }
example : ¬ Legal book cleanup .one (.discard [r 0]) := by decide
example : ¬ Legal book cleanup .one (.discard [r 0, r 0]) := by decide
example : (play? book cleanup (.act .one (.discard [r 0, r 1]))).map State.active = some .two := by decide
private def expiring := { attackers with
  step := .cleanup, cards := [{ fighter .one with damage := 3 }], effects := [growthEffect (r 0) 0] }
example : (finishCleanup expiring).effects.isEmpty ∧ (finishCleanup expiring).cards.map Card.damage = [0] :=
  by decide

end Qedh.Tests.BasicPlay
