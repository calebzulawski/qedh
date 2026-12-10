import Qedh.Rules.CR704StateBased

namespace Qedh

/-- CR 704.7. Each protection is eligible exactly once for the two coincident causes of destruction. -/
theorem one_shield_for_simultaneous_destructions (board : Board α) (r : Ref) (o : Object α)
    (found : board.lookup r = some o) (available : o.card.regenerationChoices ≠ []) :
    replaceDestructions board [.die r .lethalDamage, .die r .deathtouch] =
      [.regenerate r o.controllerOrOwner o.card.regenerationChoices] := by
  have mem : o ∈ board := List.mem_of_find?_eq_some (by simpa [Board.lookup] using found)
  have stored : o.card.regeneration.isEmpty = false := by
    cases h : o.card.regeneration with
    | nil => simp [Card.regenerationChoices,h] at available
    | cons => rfl
  have any : board.any (fun o => !o.card.regeneration.isEmpty) = true :=
    List.any_eq_true.mpr ⟨o,mem,by simp [stored]⟩
  simp [replaceDestructions, any, StateBasedAction.destruction?, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop,
    found, available, List.lookup, guard]

/-- CR 704.3, 704.7. Replacing destruction leaves every independently
applicable state-based action in the simultaneous event. -/
theorem mem_replaceDestructions_of_independent (b : Board α) (actions : List StateBasedAction)
    (a : StateBasedAction) (member : a ∈ actions) (independent : a.destruction? = none) :
    a ∈ replaceDestructions b actions := by
  unfold replaceDestructions
  dsimp only [Id.run, Bind.bind, Pure.pure]
  split
  · exact member
  · apply List.mem_append_left
    exact List.mem_filter.mpr ⟨member, by simp [independent]⟩

/-- CR 702.12b. No destruction or replacement takes place, even with unused protection. -/
theorem indestructible_no_replacement [DecidableEq α] (book : Rulebook α) (s : State α) (r : Ref)
    (o : Object α) (found : s.board.lookup r = some o)
    (ind : o.values.face.keywords.contains .indestructible = true) :
    destroyPermanent? book s r = some s := by
  have immune : o.canBeDestroyed = false := by
    simp only [Object.canBeDestroyed, ind, Bool.not_true, Bool.and_false]
  simp [destroyPermanent?, found, immune, guard]

end Qedh
