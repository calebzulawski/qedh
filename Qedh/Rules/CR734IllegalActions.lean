import Qedh.Play

namespace Qedh

variable [DecidableEq α] {book : Rulebook α} {start before after : State α}
  {moves prior : List Move} {move : Move}

/-- CR 734.1. A rejected complete move has no successor in the small-step
relation, including when the proposal was legal but its payment failed. -/
theorem Play.applyMove_rejected_iff :
    Play.applyMove book before move = .error ⟨.now before, move⟩ ↔
      ¬ ∃ after, Transitions book before move after := by
  simp only [← play_iff]
  unfold Play.applyMove
  cases play? book before move <;> simp

/-- When an announcement is illegal, no choice of payment can complete it. -/
theorem Play.reject_illegal_action (p : Player) (action : Action)
    (illegal : isLegal book before p action = false) (payment : Payment) :
    Play.act book before p action payment = .error ⟨.now before, .act p action payment⟩ := by
  apply applyMove_rejected_iff.mpr
  rintro ⟨_, transition⟩
  have accepted := isLegal_iff.mpr transition.action_legal
  simp [illegal] at accepted

/-- Failure to complete an action rejects it even if its proposal passed
the legality check and an intermediate payment state was constructed. -/
theorem Play.reject_unfinished_action (p : Player) (action : Action) (payment : Payment)
    (unfinished : applyChoice book before p action payment = none) :
    Play.act book before p action payment = .error ⟨.now before, .act p action payment⟩ := by
  apply applyMove_rejected_iff.mpr
  rintro ⟨_, transition⟩
  cases transition.1 with
  | act _ _ finished => simp [unfinished] at finished

/-- CR 117.3d, 734.2. Passing is legal exactly for the player currently
holding priority, including in the position retained after a rejected cast. -/
theorem State.may_pass_iff (s : State α) (p : Player) (book : Rulebook α) :
    isLegal book s p .pass = true ↔ s.priorityHolder? book = some p := by
  rw [isLegal_iff, s.priorityHolder_iff p book]
  constructor
  · rintro ⟨active, ⟨basic, step, checkpoint⟩, _, window⟩
    change s.window = .priority p at window
    obtain ⟨stable, waiting⟩ := checkpoint (by simp [window, Window.checksState])
    refine ⟨active, step, window, stable, waiting, ?_⟩
    cases tokens : s.tokenChoice <;> cases draw : s.drawChoice <;> cases damage : s.damageChoice <;>
      simp_all [State.procedure, GameProcedure.allowsBasicPlay]
  · rintro ⟨active, step, window, stable, waiting, tokens, draw, damage⟩
    refine ⟨active, ⟨?_, step, fun _ => ⟨stable, waiting⟩⟩, rfl, window⟩
    simp [State.procedure, active, tokens, draw, damage, window, GameProcedure.allowsBasicPlay, Window.inBasicPlay]

/-- The state reached by a committed prefix can be used as a starting position for any continuation. -/
theorem Plays.replay_append (committed : Plays book start prior before) (rest : List Move) :
    replay book start (prior ++ rest) = replay book before rest := by
  simp only [replay, List.foldlM_append]
  change (replay book start prior).bind _ = _
  rw [replay_iff.mpr committed]
  rfl

/-- A rejected replay splits at an actual refused move. All earlier moves
have derivations and the refusal is evaluated in the position they reached. -/
theorem replay_rejected_iff :
    replay book start moves = none ↔
      ∃ prior move rest before, moves = prior ++ move :: rest ∧
        Plays book start prior before ∧ ¬ ∃ after, Transitions book before move after := by
  constructor
  · induction moves generalizing start with
    | nil => simp [replay]
    | cons move rest ih =>
      intro rejected
      cases step : play? book start move with
      | none =>
        exact ⟨[], move, rest, start, rfl, .nil _, by simp [← play_iff, step]⟩
      | some next =>
        have tail : replay book next rest = none := by
          simpa [replay, List.foldlM_cons, step] using rejected
        obtain ⟨prior, bad, suffix, before, eq, played, refused⟩ := ih tail
        exact ⟨move :: prior, bad, suffix, before, by simp [eq], .cons (play_iff.mp step) played, refused⟩
  · rintro ⟨prior, bad, rest, before, rfl, committed, refused⟩
    rw [committed.replay_append]
    cases step : play? book before bad with
    | none => simp [replay, List.foldlM_cons, step]
    | some next => exact False.elim (refused ⟨next, play_iff.mp step⟩)

/-- The length of the accepted prefix is the unique boundary. Every prefix
up to that length succeeds. Every longer prefix includes the refused move. -/
theorem Plays.accepted_prefix_length (committed : Plays book start prior before)
    (refused : play? book before move = none) (rest : List Move) (n : Nat) :
    (replay book start ((prior ++ move :: rest).take n)).isSome = true ↔ n ≤ prior.length := by
  induction committed generalizing n with
  | nil => cases n <;> simp [replay, List.foldlM_cons, refused]
  | cons step _ ih =>
    cases n with
    | zero => simp [replay]
    | succ n => simpa [replay, List.foldlM_cons, play_iff.mpr step] using ih refused n

/-- CR 734.2. After a refusal, a replacement sequence succeeds exactly
when it can be played from the full position immediately before the refusal.
This includes passing priority and retrying a cast with a different payment. -/
theorem Plays.retry_after_rejection (committed : Plays book start prior before)
    (refused : Play.applyMove book before move = .error ⟨.now before, move⟩) (rest : List Move) :
    replay book start (prior ++ move :: rest) = none ∧
      (Plays book start (prior ++ rest) after ↔ Plays book before rest after) := by
  exact ⟨replay_rejected_iff.mpr ⟨prior, move, rest, before, rfl, committed,
    Play.applyMove_rejected_iff.mp refused⟩, by
      simp only [← replay_iff, committed.replay_append]⟩

end Qedh
