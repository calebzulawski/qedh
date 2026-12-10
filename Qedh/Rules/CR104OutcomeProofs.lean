import Qedh.Rules.CR704StateBased

namespace Qedh

variable {α : Type} [DecidableEq α] (board : Board α) (book : Rulebook α)

/-- CR 104.2a, 104.3f. The other player's sole effective loss suffices
even if the survivor cannot win, and even if the event also names a winner. -/
theorem Board.survivor_wins (p : Player) (winner : Option Player)
    (loss : board.permitsGameResult book .lose p = true) :
    board.effectOutcome book [p] winner = some (.winner p.opponent) := by
  cases p <;> simp [Board.effectOutcome, Outcome.ofEvent, loss, Player.opponent]

/-- An effect's direct win depends only on whether that player can win.
There is no implicit loss instruction for their opponent to prohibit. -/
theorem Board.direct_win_iff (p : Player) :
    board.effectOutcome book [] (some p) = some (.winner p) ↔
      board.permitsGameResult book .win p = true := by
  cases h : board.permitsGameResult book .win p <;> simp [Board.effectOutcome, Outcome.ofEvent, h]

theorem Board.direct_loss_iff (p : Player) :
    board.effectOutcome book [p] = some (.winner p.opponent) ↔ board.permitsGameResult book .lose p = true := by
  cases h : board.permitsGameResult book .lose p <;> cases p <;>
    simp [Board.effectOutcome, Outcome.ofEvent, h, Player.opponent]

/-- CR 104.4a. A simultaneous loss for both players draws the duel
exactly when both losses occur. An explicit win in the event cannot change this. -/
theorem Board.simultaneous_losses_draw_iff (winner : Option Player) :
    board.effectOutcome book [.one,.two] winner = some .draw ↔
      board.permitsGameResult book .lose .one = true ∧ board.permitsGameResult book .lose .two = true := by
  cases a : board.permitsGameResult book .lose .one <;> cases b : board.permitsGameResult book .lose .two <;>
    cases w : winner.filter (board.permitsGameResult book .win) <;> simp [Board.effectOutcome, Outcome.ofEvent, a, b, w]

/-- CR 704.5a–c. Following a check, only low life or poison can still
cause a loss on a new board unless the player fails a fresh draw. -/
theorem State.loss_after_check (s : State α) (p : Player) :
    s.finishStateBasedCheck.lossAtCheck board book p = true ↔
      (s.life p ≤ 0 ∨ 10 ≤ (s.playerCounters p).count .poison) ∧
        board.permitsGameResult book .lose p = true := by
  cases p <;> simp [State.lossAtCheck, State.finishStateBasedCheck, PerPlayer.both, PerPlayer.get]

end Qedh
