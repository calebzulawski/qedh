import Qedh.Rules.CR701Shuffle
import Qedh.Rules.CR400ZoneProofs

namespace Qedh

/-- If all but at most one card were held aside, every legal shuffle gives
the original order. This is why resolution can proceed without a witness. -/
theorem ShuffleOutcome.forced_unique (before held after : List Ref) (distinct : before.Nodup)
    (few : (before.filter (!held.contains ·)).length ≤ 1) (ok : ShuffleOutcome before held after) :
    after = before := by
  induction before generalizing after with
  | nil => simpa using ok.1
  | cons a tail ih =>
    cases after with
    | nil =>
      have := ok.1.length_eq
      simp at this
    | cons b rest =>
      have member : b ∈ a :: tail := ok.1.mem_iff.mp List.mem_cons_self
      have same : a = b := by
        apply Classical.byContradiction
        intro different
        have unheldA : a ∉ held := by
          intro ha
          have := ok.2 a ha List.mem_cons_self
          simp [List.idxOf_cons,Bool.beq_eq_decide_eq,Ne.symm different] at this
        have unheldB : b ∉ held := by
          intro hb
          have := ok.2 b hb member
          simp [List.idxOf_cons,Bool.beq_eq_decide_eq,different] at this
        have inTail : b ∈ tail := (List.mem_cons.mp member).resolve_left (Ne.symm different)
        have free : b ∈ tail.filter (!held.contains ·) := by simp [inTail,unheldB]
        have empty : (tail.filter (!held.contains ·)).length = 0 := by simpa [unheldA] using few
        rw [List.length_eq_zero_iff.mp empty] at free
        exact List.not_mem_nil free
      subst b
      apply congrArg (List.cons a)
      apply ih rest (List.nodup_cons.mp distinct).2
      · apply Nat.le_trans _ few
        simp only [List.filter_cons]
        split <;> simp
      · refine ⟨List.Perm.cons_inv ok.1, ?_⟩
        intro r heldR inTail
        have ne : a ≠ r := fun eq => (List.nodup_cons.mp distinct).1 (eq ▸ inTail)
        have := ok.2 r heldR (List.mem_cons_of_mem _ inTail)
        simpa [List.idxOf_cons,Bool.beq_eq_decide_eq,ne] using this

/-- CR 701.24b/e. When at most one card is free to move, the prior order
is the unique legal outcome and the shuffle occurrence still happens. -/
theorem beginShuffle_forced [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (actor owner : Player) (held : List Ref) (few : ((s.library owner).filter (!held.contains ·)).length ≤ 1) :
    beginShuffle book s origin actor owner held =
        recordEvent book (s.renewInspectedLibraryCards owner ((s.library owner).filter (!held.contains ·)))
          (.libraryShuffled ⟨actor,owner,origin.id,origin.controller⟩) ∧
    ∀ order, ShuffleOutcome (s.library owner) held order ↔ order = s.library owner := by
  refine ⟨by simp only [beginShuffle, if_pos few], fun order => ⟨?_,?_⟩⟩
  · exact ShuffleOutcome.forced_unique _ _ order (s.zone_refs_distinct (.library owner)) few
  · rintro rfl
    exact ShuffleOutcome.identity _ _

end Qedh
