import Qedh.Rules.CR401Library
import Qedh.Rules.CR405Stack

namespace Qedh

/-- CR 701.24a/b. A possible random outcome is any permutation of the
library that leaves each card held aside by a search in its prior slot. -/
def ShuffleOutcome (before held after : List Ref) : Prop :=
  after.Perm before ∧ ∀ r ∈ held, r ∈ before → after.idxOf r = before.idxOf r

instance (before held after : List Ref) : Decidable (ShuffleOutcome before held after) := by
  unfold ShuffleOutcome
  infer_instance

theorem ShuffleOutcome.whole (before after : List Ref) : ShuffleOutcome before [] after ↔ after.Perm before := by
  simp [ShuffleOutcome]

theorem ShuffleOutcome.identity (before held : List Ref) : ShuffleOutcome before held before := by
  simp [ShuffleOutcome]

/-- The referee supplies the hidden random outcome. Triggers identify the
shuffler and the library's owner and reveal no part of the permutation. -/
def applyShuffle? [DecidableEq α] (book : Rulebook α) (s : State α) (event : ShuffleEvent)
    (held order : List Ref) : Option (State α) := do
  guard (decide (ShuffleOutcome (s.library event.library) held order))
  let ordered := s.setLibraryOrder event.library order
  let participants := order.filter (!held.contains ·)
  return recordEvent book (ordered.renewInspectedLibraryCards event.library participants) (.libraryShuffled event)

theorem applyShuffle_iff [DecidableEq α] (book : Rulebook α) (s : State α) (event : ShuffleEvent)
    (held order : List Ref) :
    (applyShuffle? book s event held order).isSome = true ↔ ShuffleOutcome (s.library event.library) held order := by
  unfold applyShuffle?
  by_cases h : ShuffleOutcome (s.library event.library) held order <;> simp [h,guard]

/-- CR 701.24e. Zero or one free cards give exactly one possible order and
still cause a shuffle event. Other libraries await an external outcome. -/
def beginShuffle [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (shuffler owner : Player) (held : List Ref) : State α :=
  let current := s.library owner
  let participants := current.filter (!held.contains ·)
  if participants.length ≤ 1 then
    recordEvent book (s.renewInspectedLibraryCards owner participants)
      (.libraryShuffled ⟨shuffler,owner,origin.id,origin.controller⟩)
  else {s with resolutionPrompt := some ⟨shuffler,.shuffleOutcome owner held,origin,[]⟩}

end Qedh
