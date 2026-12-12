import Qedh.Game

namespace Qedh

variable {α : Type} [DecidableEq α] (book : Rulebook α) (s : State α)

private theorem no_checkpoint_without_priority (h : s.procedure.priorityDue? = none) :
    s.priorityCheckpoint? book = none := by simp [State.priorityCheckpoint?, h]

omit [DecidableEq α] in
private theorem no_priority_in_closed_window (closed : s.window.checksState = false) :
    s.procedure.priorityDue? = none := by
  cases h : s.procedure.priorityDue? with
  | none => rfl
  | some p =>
    have w := ((s.priorityDue_iff p).mp h).2.2.2.2
    simp [w, Window.checksState] at closed

private theorem no_batch_in_closed_window (closed : s.window.checksState = false) :
    s.stateBasedBatch? book = none := by
  have no := no_checkpoint_without_priority book s (no_priority_in_closed_window s closed)
  simp only [State.stateBasedBatch?, no]
  split
  · rename_i part ending
    cases out : s.outcome <;> cases tokens : s.tokenChoice <;> cases draw : s.drawChoice <;>
      cases damage : s.damageChoice <;>
      simp_all [State.procedure]
    cases win : s.window <;> cases prompt : s.resolutionPrompt <;> simp_all [Window.checksState]
  · rfl

/-- CR 704.4. No state-based actions can be performed while a spell or ability resolves. -/
theorem no_state_based_actions_during_resolution (resolving : s.window = .resolving) :
    stateBasedRound s order keep book shields = none := by
  simp [stateBasedRound, no_batch_in_closed_window book s (by simp [resolving, Window.checksState])]

/-- CR 704.4. Suspending for an answer cannot introduce a state-based check.
This includes the interval in which the resolving spell is searching. -/
theorem awaiting_input_defers_state_based_actions (waiting : s.procedure.awaitingInput = true) :
    stateBasedRound s order keep book shields = none := by
  have due : s.procedure.priorityDue? = none := by
    cases h : s.procedure <;> simp_all [GameProcedure.awaitingInput, GameProcedure.priorityDue?]
  have no := no_checkpoint_without_priority book s due
  have batch : s.stateBasedBatch? book = none := by
    cases h : s.procedure <;> simp_all [State.stateBasedBatch?, GameProcedure.awaitingInput]
  simp [stateBasedRound, batch]

theorem State.closed_checkpoint (closed : s.window.checksState = false)
    (order : List Nat) (keep : List Ref) (shields : List (Ref × ResolutionSubject))
    (p : Player) (choices : List TriggerChoice) :
    s.priorityHolder? book = none ∧
    play? book s (.stateBased order keep shields) = none ∧
    play? book s (.stackTriggers p choices) = none := by
  have no := no_checkpoint_without_priority book s (no_priority_in_closed_window s closed)
  refine ⟨by simp [State.priorityHolder?, no], ?_, ?_⟩ <;>
    apply Option.eq_none_iff_forall_ne_some.mpr <;> intro t accepted
  · cases (play_iff.mp accepted).1 with
    | stateBased _ _ _ checked => simp [stateBasedRound, no_batch_in_closed_window book s closed] at checked
  · cases (play_iff.mp accepted).1 with
    | stackTriggers _ _ checked => simp [stackTriggers?, no] at checked

/-- CR 117.5, 704.3. At the start of a check, any nonempty state-based batch
precedes a new trigger placement and the priority grant. -/
theorem State.stateBased_before_triggers (step : s.step ≠ .untap)
    (window : s.procedure.priorityDue? = some holder) (work : pending s book ≠ [])
    (beforePlacement : s.continuingTriggerBatch = [])
    (p : Player) (choices : List TriggerChoice) :
    s.priorityCheckpoint? book = some (.stateBased (pending s book)) ∧
    s.priorityHolder? book = none ∧ stackTriggers? s p choices book = none := by
  have due : s.priorityCheckpoint? book = some (.stateBased (pending s book)) := by
    cases h : pending s book <;> simp_all [State.priorityCheckpoint?, guard]
  simp [State.priorityHolder?, stackTriggers?, due]

/-- CR 704.5a–c. A permitted loss is included in the simultaneous batch
regardless of any destruction replacements for other actions. -/
theorem State.loss_pending_at_check (p : Player) (loses : s.lossAtCheck s.board book p = true) :
    .lose p ∈ pending s book := by
  have preserve (batch : List StateBasedAction) (member : .lose p ∈ batch) :
      .lose p ∈ replaceDestructions s.board batch := by
    unfold replaceDestructions
    dsimp only
    split
    · exact member
    · apply List.mem_append_left
      exact List.mem_filter.mpr ⟨member, rfl⟩
  apply preserve
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_filterMap.mpr
  exact ⟨p, by cases p <;> simp, by simp [loses]⟩

theorem State.loss_pending_at_nonpositive_life (p : Player) (life : s.life p ≤ 0)
    (mayLose : s.board.permitsGameResult book .lose p = true) : .lose p ∈ pending s book :=
  s.loss_pending_at_check book p (by simp [lossAtCheck, life, mayLose])

theorem State.loss_pending_after_failed_draw (p : Player) (missed : s.failedDraw p = true)
    (mayLose : s.board.permitsGameResult book .lose p = true) : .lose p ∈ pending s book :=
  s.loss_pending_at_check book p (by simp [lossAtCheck, missed, mayLose])

theorem State.loss_pending_at_ten_poison (p : Player) (poison : 10 ≤ (s.playerCounters p).count .poison)
    (mayLose : s.board.permitsGameResult book .lose p = true) : .lose p ∈ pending s book :=
  s.loss_pending_at_check book p (by simp [lossAtCheck, poison, mayLose])

end Qedh
