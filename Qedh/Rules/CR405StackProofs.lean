import Qedh.Game

namespace Qedh

/-- CR 405.1–2. Every stack position contains exactly a live spell from the
derived board or a separately stored ability occurrence. -/
theorem State.mem_stack_iff (s : State α) (item : StackObject α) :
    item ∈ s.stack ↔ match item with
      | .spell o => o ∈ s.board ∧ o.zone = .stack
      | .ability a => a ∈ s.stackAbilities := by
  unfold State.stack
  rw [(orderedBy_perm _ _).mem_iff, List.mem_append, List.mem_filterMap, List.mem_map]
  cases item with
  | spell o =>
    constructor
    · rintro (⟨card, member, result⟩ | ⟨_, _, impossible⟩)
      · cases place : card.card.place <;> simp [place] at result
        subst o
        exact ⟨member, by simp [Object.zone, place, Place.zone]⟩
      · cases impossible
    · rintro ⟨member, stack⟩
      left
      refine ⟨o, member, ?_⟩
      cases h : o.card.place <;> simp_all [Object.zone, Place.zone]
      rename_i zone holder
      cases zone <;> contradiction
  | ability a =>
    constructor
    · rintro (⟨card, _, result⟩ | ⟨entry, member, eq⟩)
      · cases place : card.card.place <;> simp [place] at result
      · cases eq; exact member
    · exact fun h => Or.inr ⟨a, h, rfl⟩

/-- CR 405.2. For every position, spells and abilities share one order.
A later entry has a smaller position and resolves before an older entry. -/
theorem State.stack_by_position (s : State α) :
    s.stack.Pairwise (fun a b => a.position ≤ b.position) :=
  orderedBy_positions StackObject.position _

/-- CR 405.2. Making room for an incoming spell or ability raises the
position of each older spell, including spells belonging to its opponent. -/
theorem State.raise_stack_spell (s : State α) {i : Nat} {c : Card α} (atSlot : s.cards[i]? = some c)
    (live : c.ceased = false) (spell : c.place.zone c.owner = .stack) :
    ((s.makeRoomAtTop .stack).cards[i]?).map Card.position = some (c.position + 1) := by
  simp [State.makeRoomAtTop, List.getElem?_map, atSlot, live, spell]

/-- An ability acquires the newest position without becoming a card or moving
its source. Older abilities retain their identities, targets and order. -/
theorem State.pushAbility_placement (s : State α) (a : AbilityInstance α) (targets : List Target) :
    (s.pushAbility a targets).stackAbilities =
      ⟨a, targets, 0, []⟩ :: s.stackAbilities.map (fun e => {e with position := e.position + 1}) ∧
    (s.pushAbility a targets).cards = (s.makeRoomAtTop .stack).cards := ⟨rfl, rfl⟩

/-- CR 405.4. A spell characteristic test on a stacked ability cannot consult
its source. Its captured instructions still belong to the ability. -/
theorem StackedAbility.spell_filter [DecidableEq α] (a : StackedAbility α) (ctx : TargetContext α)
    (f : ObjectFilter) (p : Option Player) (book : Rulebook α) :
    StackFilter.matches ctx (.ability a) p (.spell f) = false ∧
      (StackObject.ability a).bodies? book = a.ability.program.bodies? ∧
      (StackObject.ability a).controller = a.ability.controller := by
  cases h : a.ability.origin <;> cases d : a.ability.delayed <;>
    simp [StackFilter.matches, StackFilter.matchesEvent, StackObject.resolutionEvent,
      StackObject.spellOrAbilityInfo, StackObject.controller, StackObject.bodies?, h, d]

/-- CR 405.3. The active player's pending objects go on first even when the
other player's trigger was recorded earlier. -/
theorem State.active_places_first (s : State α) (hasTrigger : s.active ∈ s.triggersToPlace.map AbilityInstance.controller) :
    s.nextTriggerController? = some s.active := by
  simp [nextTriggerController?, Seating.nextChooser?, duel_order, hasTrigger]

/-- CR 405.5 at the play interface. Passing after the other player either
resolves the current top or advances an empty stack to the next step. -/
theorem Transitions.final_pass [DecidableEq α] {book : Rulebook α} {s t : State α}
    (pass : Transitions book s (.act p .pass payment) t) (previous : s.passed = true) :
    t = s.observeGameTransition (match s.stack.head? with
      | some top => resolveTop book s.finishStateBasedCheck top
      | none => advanceStep s.finishStateBasedCheck book) book := by
  cases pass.1 with
  | act legal _ applied =>
    have w : s.window = .priority p := legal.2.2.2
    simp [applyChoice, w, Window.checksState] at applied
    rw [← applied, consecutive_passes book s.finishStateBasedCheck p previous]
    rfl

/-- CR 405.6a. Registering a delayed trigger during resolution cannot put
it on the stack. Only a later matching event can make an occurrence wait. -/
theorem State.registerDelayed_keeps_stack (s : State α) (origin : StackObject α)
    (condition : Trigger) (lifetime : DelayedLifetime) (body : AbilityBody) (test : Option (RuleCondition [])) :
    (s.registerDelayed origin condition lifetime body test).stack = s.stack := by
  unfold registerDelayed
  split <;> rfl

end Qedh
