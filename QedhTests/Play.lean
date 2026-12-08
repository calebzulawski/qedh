import Qedh

namespace Qedh.Tests.PlayAPI
open Cards

-- Bob has already received priority after Alice passed. One more pass
-- resolves the waiting creature spell, leaving this turn's step unchanged.
private def response : State Text where
  turn := 7
  step := .postcombatMain
  window := .priority .two
  passed := true
  life := ⟨9, 15⟩
  cards := [{printed := grizzlyBears, owner := .one, place := .stack .one}]

#guard Play.decision response == .priority .two
#guard (Play.act book response .two .pass).toOption.any fun s =>
  s.turn == 7 && s.step == .postcombatMain && s.stack.isEmpty &&
  s.cards[0]?.any (fun c => c.place == .battlefield .one && c.generation == 1) && s.life == response.life
#guard (Play.act book response .one .pass).isOk == false

private def fighter : Card Text :=
  { printed := grizzlyBears, owner := .two, place := .battlefield .two, controlledSinceTurnBegan := some .two }
private def combat : State Text :=
  { cards := [fighter], turn := 8, step := .beginCombat, active := .two, window := .priority .two }

private def paused := Play.nextTurn book combat
#guard paused.reason == .needsChoice (.attackers .two)
#guard paused.state.turn == 8 && paused.state.step == .attackers && paused.state.window == .turnAction
#guard (Play.nextStep book combat).state == paused.state
#guard paused.moves == [.act .two .pass, .act .one .pass]
#guard (Play.nextTurn book combat .decline).state.turn == 9

-- Resume at the returned position, declare an attacker and observe damage.
#guard (Play.act book paused.state .two (.attack [⟨0,0⟩])).toOption.any fun s =>
  let r := Play.advance book s (.atStep ⟨8, .endCombat⟩)
  r.reason == .reached && r.state.life .one == 18 && r.state.cards[0]?.any Card.tapped

#guard (Play.advance book combat (.atStep ⟨8, .blockers⟩) .decline).reason == .missed
#guard (Play.advance book combat (.afterStep (.now combat)) .ask 1).reason == .moveLimit
#guard (Play.advance book {combat with life := ⟨0,15⟩} (.afterStep (.now combat))).reason ==
  .gameOver (.winner .two)

-- The first source can make either color. Preparing a concrete payment
-- must leave it available for blue when a second source produces only green.
private def twoColor : State Text where
  cards := [
    { printed := {grizzlyBears with cost := some {exact := [.colored .green, .colored .blue]}},
      owner := .one, place := .hand },
    { printed := {forest with subtypes := [.forest, .island]}, owner := .one, place := .battlefield .one },
    { printed := forest, owner := .one, place := .battlefield .one }]
#guard (Play.prepareCast? book twoColor .one ⟨0,0⟩).any fun m =>
  (Play.applyMove book twoColor m).toOption.any (fun s => s.stack.length == 1 && s.mana .one == [])

end Qedh.Tests.PlayAPI
