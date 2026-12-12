import Qedh.Rules.CR701Scry
import Qedh.Rules.CR400ZoneProofs

namespace Qedh

theorem State.lookAtTop_sublist (s : State α) (p : Player) (n : Nat) :
    (s.lookAtTop p n).cards.Sublist (s.library p) := by
  apply List.Sublist.map
  exact (List.take_sublist ..).trans List.filter_sublist

/-- For any starting position and library size, every accepted top/bottom
allocation yields a permutation of the entire original library. This also
covers transient noncard objects interleaved with the inspected cards. -/
theorem State.scryOrder_perm (s : State α) (p : Player) (n : Nat) (choice : LibrarySplit)
    (ok : choice.Valid (s.lookAtTop p n).cards) :
    (choice.order ((s.library p).filter (!(s.lookAtTop p n).cards.contains ·))).Perm (s.library p) := by
  let seen := (s.lookAtTop p n).cards
  let prior := s.library p
  have sub : seen.Sublist prior := s.lookAtTop_sublist p n
  have unique : prior.Nodup := s.zone_refs_distinct (.library p)
  have kept : seen.Perm (prior.filter seen.contains) := by
    apply List.perm_iff_count.mpr
    intro r
    have others : (prior.filter seen.contains).Nodup := unique.filter _
    rw [(sub.nodup unique).count,others.count]
    by_cases present : r ∈ seen
    · simp [present,sub.subset present]
    · simp [present]
  exact (choice.order_perm ok _).trans ((kept.append_right _).trans (List.filter_append_perm seen.contains prior))

/-- While a participant owes a nontrivial choice, collection changes only
the decision prompt. Cards and pending triggers across all seats stay fixed. -/
theorem collectScry_awaits [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (prior : List (LibraryLook × LibrarySplit)) (look : LibraryLook) (later : List LibraryLook)
    (nonempty : look.cards ≠ []) :
    collectScry book s origin prior (look :: later) =
      {s with resolutionPrompt := some ⟨look.player,.scry ⟨prior,look,later,none⟩,origin,[]⟩} := by
  simp [collectScry,collectLibrarySplits,nonempty]

end Qedh
