import Qedh.Rules.CR603Events

namespace Qedh

def TargetContext.hasLiveTarget (ctx : TargetContext α) : Target → Bool
  | .object r => (ctx.board.lookup r).isSome
  | .ability id => (ctx.lookup (.ability id)).isSome
  | .player _ => true

/-- CR 115.7e, 601.2c, 603.2e, 707.10c. A stack object establishes one
relationship with each distinct target. Changing positions within an
assignment preserves any relationship present on both sides of the change. -/
def SpellOrAbilityInfo.targetAcquisitions (item : SpellOrAbilityInfo) (ctx : TargetContext α)
    (previous : List Target := []) : List GameEvent :=
  (item.targets.eraseDups.filter fun t => !previous.contains t && ctx.hasLiveTarget t).map (.becameTarget item)

theorem SpellOrAbilityInfo.targetAcquisition_iff (item : SpellOrAbilityInfo) (ctx : TargetContext α)
    (previous : List Target) (target : Target) :
    .becameTarget item target ∈ item.targetAcquisitions ctx previous ↔
      target ∈ item.targets ∧ target ∉ previous ∧ ctx.hasLiveTarget target = true := by
  simp only [targetAcquisitions, List.mem_map, List.mem_filter, mem_eraseDups,
    Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  constructor
  · rintro ⟨other, ⟨member, absent, live⟩, h⟩
    cases h
    exact ⟨member, absent, live⟩
  · rintro ⟨member, absent, live⟩
    exact ⟨target, ⟨member, absent, live⟩, rfl⟩

private def Trigger.watchesTargeting : Trigger → Bool
  | .becomesTarget .. => true
  | .attachedPlayerEvent inner | .duringStep _ inner | .otherObject inner => inner.watchesTargeting
  | .either a b => a.watchesTargeting || b.watchesTargeting
  | _ => false

private def Ability.watchesTargeting [DecidableEq α] (book : Rulebook α) : Ability α → Bool
  | .bearerGrants _ inner => inner.watchesTargeting book
  | ability => ((ability.text? book).bind AbilityText.triggerDeclaration?).any (·.condition.watchesTargeting)

/-- A conservative test for active or granted observers. With continuous
effects or stickers, inspect the derived board when dispatching occurrences. -/
def State.mayObserveTargeting [DecidableEq α] (s : State α) (book : Rulebook α) : Bool :=
  !s.effects.isEmpty || s.delayedAbilities.any (·.condition.watchesTargeting) ||
    s.cards.any fun c => !c.ceased && (!c.stickers.isEmpty ||
      c.characteristicFace.abilities.any (·.watchesTargeting book))

def recordTargetAcquisitions [DecidableEq α] (book : Rulebook α) (s : State α)
    (item : SpellOrAbilityInfo) (previous : List Target := []) : State α :=
  if item.targets.isEmpty || !s.mayObserveTargeting book then s else
    let ctx : TargetContext α := {board := s.board, abilities := s.stackAbilities}
    recordEventBatchOn book ctx.board s (item.targetAcquisitions ctx previous)

theorem recordTargetAcquisitions_preserves_stack [DecidableEq α] (book : Rulebook α) (s : State α)
    (item : SpellOrAbilityInfo) (previous : List Target) :
    let next := recordTargetAcquisitions book s item previous
    next.cards = s.cards ∧ next.stackAbilities = s.stackAbilities := by
  unfold recordTargetAcquisitions
  split <;> exact ⟨rfl, rfl⟩

end Qedh
