import Qedh.Play
import Qedh.Cards.Library

namespace Qedh.Tests.GameResults
open Cards Oracle.Builtin

private def permanent (face : Face Text) (p : Player) : Card Text :=
  {printed := face, owner := p, place := .battlefield p}

/-- CR 704.3, 704.5a–c. The Angel prevents the first loss attempt and dies
in that same batch. Low life and poison apply again. An old missed draw cannot
kill the player on the second check, but a new missed draw can. -/
theorem protection_leaves_in_batch : (do
    let old : Ref := ⟨0,0⟩
    let angel := {permanent cardPlatinumAngel .one with damage := 4}
    let initial : State Text := {cards := [angel], failedDraw := ⟨true,false⟩}
    guard (pending initial book == [.die old .lethalDamage])
    let survived ← play? book initial (.stateBased [])
    guard (survived.failedDraw == .both false && (pending survived book).isEmpty &&
      survived.outcome.isNone && (survived.board.lookup old.next).any (·.zone == .graveyard .one))
    let poisoned ← play? book {initial with playerCounters := ⟨List.replicate 10 .poison,[]⟩} (.stateBased [])
    let noLife ← play? book {initial with life := ⟨0,20⟩} (.stateBased [])
    return [poisoned,noLife,survived.draw .one book].all (fun s => pending s book == [.lose .one] &&
      (play? book s (.stateBased [])).any (·.outcome == some (.winner .two)))) = some true := by decide +kernel

/-- CR 104.3c, 704.5b. An empty check before a pass consumes the missed
draw. A subsequent zone change has no occasion to act on it. -/
theorem missed_draw_expires_on_pass : (do
    let s : State Text := {cards := [permanent cardPlatinumAngel .one]}
    let attempted := s.draw .one book
    guard (attempted.failedDraw.one && (pending attempted book).isEmpty)
    let after ← play? book attempted (.act .one .pass)
    let gone := after.moveToTop ⟨0,0⟩ .library
    return !after.failedDraw.one && (pending gone book).isEmpty && gone.outcome.isNone) = some true := by decide +kernel

/-- CR 101.2, 104.2b, 104.3e, 609.3. Both prohibited instructions
are skipped. Resolution continues and the spell reaches its owner's graveyard. -/
theorem prohibited_results_during_resolution : (do
    let face : Face Text := {name := "Spell", types := [.sorcery], abilities := [.text (.spell {instructions := [
      .winGame .controller, .loseGame (.one (.specified .one)), .changeLife .controller 3]})]}
    let spell : Card Text := {printed := face, owner := .two, place := .stack .two}
    let s : State Text := {cards := [permanent cardPlatinumAngel .one,spell]}
    let after ← replay book s [.act .one .pass,.act .two .pass]
    return after.outcome.isNone && after.life.two == 23 && after.stack.isEmpty &&
      (after.board.inZone (.graveyard .two)).map (·.ref.slot) == [1]) = some true := by decide +kernel

/-- CR 101.2, 104.2a/b, 104.3a, 121.6. A prohibited replacement win
still replaces the draw. A direct win has no implicit loss for the opponent.
Both concession and being the sole remaining player bypass a win prohibition. -/
theorem prohibited_win_replaces_draw : (do
    let initial : State Text := {cards := [permanent cardPlatinumAngel .one, permanent cardLaboratoryManiac .two]}
    let skipped := initial.draw .two book
    guard (skipped.outcome.isNone && !skipped.failedDraw.two && skipped.drawsThisTurn.two == 0)
    let conceded ← play? book skipped (.concede .one)
    let ally : State Text := {cards := [permanent cardPlatinumAngel .one, permanent cardLaboratoryManiac .one]}
    let wins := ally.draw .one book
    let cantWin : Face Text := {
      name := "Observer", types := [.enchantment],
      abilities := [.text (.staticRules {prohibitions := [.gameResult .win .controller]})]}
    let s : State Text := {cards := [permanent cantWin .one], life := ⟨20,0⟩}
    let ended ← play? book s (.stateBased [])
    return conceded.outcome == some (.winner .two) && wins.outcome == some (.winner .one) &&
      pending s book == [.lose .two] && ended.outcome == some (.winner .one)) = some true := by decide +kernel

end Qedh.Tests.GameResults
