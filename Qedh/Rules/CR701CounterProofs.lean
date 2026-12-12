import Qedh.Rules.CR701Actions

namespace Qedh

private theorem resources_after_move (s : State α) (r : Ref) (to : Place) (b : Board α) :
    let moved := s.moveToTop r to (before := some b)
    moved.mana = s.mana ∧ moved.life = s.life := by
  unfold State.moveToTop
  dsimp only
  repeat' first | (apply And.intro <;> rfl) | split
  all_goals simp_all [State.edit, State.makeRoomAtTop, State.rememberSources]

private theorem counterSpell_resources_of_success (s t : State α) [DecidableEq α] (book : Rulebook α) (r : Ref)
    (destination : MoveDestination) (cause : Option (StackObject α))
    (success : counterSpell? s r book destination cause = some t) : t.mana = s.mana ∧ t.life = s.life := by
  unfold counterSpell? at success
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, pure] at success
  obtain ⟨spell, _, _, _, arrived, _, _, _, rfl⟩ := success
  let moved := s.moveToTop r destination.place (before := some s.board)
  have preserved := resources_after_move s r destination.place s.board
  simp only [recordZoneChanges_mana, recordZoneChanges_life]
  change (if cause.any (fun (x : StackObject α) => x.id == StackId.spell r) then moved else moved.endDurations (.spell r)).mana = s.mana ∧
    (if cause.any (fun (x : StackObject α) => x.id == StackId.spell r) then moved else moved.endDurations (.spell r)).life = s.life
  split
  · exact preserved
  · unfold State.endDurations; split <;> exact preserved

/-- CR 701.6b. Countering any stack object, with any supported self-replacement,
preserves both players’ paid mana pools and life totals. -/
theorem counterStackObject_preserves_resources (s : State α) [DecidableEq α] (book : Rulebook α) (item : StackId)
    (destination : MoveDestination) (cause : Option (StackObject α)) :
    let done := counterStackObject book s item destination cause
    done.mana = s.mana ∧ done.life = s.life := by
  cases item with
  | ability id =>
    simp only [counterStackObject, State.endDurations]
    repeat' first | exact ⟨rfl, rfl⟩ | split
  | spell r =>
    cases h : counterSpell? s r book destination cause with
    | none => simp [counterStackObject, counterSpell, h]
    | some t => simpa [counterStackObject, counterSpell, h] using
        counterSpell_resources_of_success s t book r destination cause h
/-- An ability leaves the stack without changing any card, including a source
that was tapped or sacrificed as an activation cost. -/
theorem counterAbility_preserves_cards (s : State α) [DecidableEq α] (book : Rulebook α) (id : Nat)
    (destination : MoveDestination) (cause : Option (StackObject α)) :
    (counterStackObject book s (.ability id) destination cause).cards = s.cards := by
  simp only [counterStackObject, State.endDurations]
  repeat' first | rfl | split

end Qedh
