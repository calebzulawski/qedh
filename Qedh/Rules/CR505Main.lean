import Qedh.Rules.CR603Events

namespace Qedh

/-- CR 505.4, 703.4f, 715.3c. The active player adds lore to their
Sagas with chapter abilities in one turn-based placement before priority. -/
def State.addMainPhaseLore [DecidableEq α] (s : State α) (book : Rulebook α) : State α :=
  let board := s.board
  let requests := (board.inZone .battlefield).filterMap fun o => do
    guard (o.values.controller == some s.active && o.values.face.types.contains .enchantment &&
      o.values.face.isSaga && !(o.chapterNumbers book).isEmpty)
    return CounterRequest.mk (.object o.ref) .lore 1 (some s.active) false
  changeCounterBatch book board s requests

private def turnPosition (s : State α) := (s.step,s.window)

private theorem counterRequest_preservesTurnPosition [DecidableEq α] (request : CounterRequest)
    (book : Rulebook α) (board : Board α) (s : State α) (stamp : Nat) (prior : Option (Board α)) :
    turnPosition (request.apply book board s stamp prior).1 = turnPosition s := by
  unfold CounterRequest.apply
  simp only [Id.run, bind, pure]
  split
  · split
    · rfl
    · cases request.holder <;> rfl
  · rfl

private theorem foldCounters_preservesTurnPosition [DecidableEq α] (book : Rulebook α)
    (viewFor : CounterHolder → Board α) (stamp : Nat) (prior : Option (Board α))
    (requests : List CounterRequest) (start : State α × List CounterReceipt) :
    turnPosition (requests.foldl (fun (st,rs) request =>
      let (after,e) := request.apply book (viewFor request.holder) st stamp prior
      (after,e.elim rs (· :: rs))) start).1 = turnPosition start.1 := by
  induction requests generalizing start with
  | nil => rfl
  | cons request rest ih =>
    rw [List.foldl_cons, ih]
    exact counterRequest_preservesTurnPosition request book (viewFor request.holder) start.1 stamp prior

private theorem recordCounterReceipts_preservesTurnPosition [DecidableEq α] (book : Rulebook α)
    (s : State α) (receipts : List CounterReceipt) :
    turnPosition (recordCounterReceipts book s receipts) = turnPosition s := by
  unfold recordCounterReceipts
  split <;> rfl

private theorem changeCounterBatch_preservesTurnPosition [DecidableEq α] (book : Rulebook α) (board : Board α)
    (s : State α) (requests : List CounterRequest) :
    turnPosition (changeCounterBatch book board s requests) = turnPosition s := by
  unfold changeCounterBatch changeCounterBatchReporting
  split
  · rfl
  · cases result : applyCounterRequests book s requests (fun _ => board) with
    | mk next receipts =>
      rw [recordCounterReceipts_preservesTurnPosition]
      have stable := foldCounters_preservesTurnPosition book (fun _ => board) s.nextEffectTimestamp none requests (s,[])
      change turnPosition (applyCounterRequests book s requests (fun _ => board)).1 = turnPosition s at stable
      simpa only [result] using stable

theorem State.addMainPhaseLore_preservesTurnPosition [DecidableEq α] (s : State α) (book : Rulebook α) :
    (s.addMainPhaseLore book).step = s.step ∧ (s.addMainPhaseLore book).window = s.window := by
  have h : turnPosition (s.addMainPhaseLore book) = turnPosition s :=
    changeCounterBatch_preservesTurnPosition book s.board s _
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

end Qedh
