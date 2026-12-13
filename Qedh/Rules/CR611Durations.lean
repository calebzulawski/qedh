import Qedh.Rules.CR611Conditions
import Qedh.Rules.CR500Durations
import Qedh.Rules.CR405Stack

namespace Qedh

def Duration.condition? : Duration → Option DurationCondition
  | .asLongAs test => some test
  | _ => none

/-- CR 611.2b. A broken interval can begin again before first application
only during this stack object's own resolution. -/
def DurationWatch.observe (w : DurationWatch) (holds : Bool) : DurationWatch :=
  {w with held := holds, ended :=
    if w.resolving && !w.held && holds then false else w.ended || (w.held && !holds)}

theorem DurationWatch.ended_while_waiting (w : DurationWatch) (h : w.ended = true)
    (pending : w.resolving = false) (holds : Bool) : (w.observe holds).ended = true := by
  simp [observe,h,pending]

def Instruction.durationConditions : Instruction slots → List DurationCondition
  | .multiplyStats _ _ _ d | .continuous _ _ _ d | .becomeCopy _ _ d | .chooseDamageSource _ _ d | .createDamageRule _ d
  | .grantPlayerProtection _ _ d =>
    d.condition?.toList
  | .withResult (.gainControl _ d) body => d.condition?.toList ++ body.durationConditions
  | .withNumber _ body | .divideAmong _ _ _ _ body _ | .withCountersPlaced _ _ _ body | .withMilled _ _ body | .withSelection _ _ body | .withCaptured _ _ body | .withResult _ body | .sticker _ _ _ _ _ body => body.durationConditions
  | .withInspection _ _ body | .withZoneMoves _ body _ | .divideIntoPiles _ _ _ body _ | .choosePile _ _ body | .chooseNumber _ _ _ body => body.durationConditions
  | .reflexive action .. => action.durationConditions
  | .withSurveilled _ _ body | .continueSurveil _ _ body => body.durationConditions
  | .sequence a b | .chooseBetween _ a b | .byPlayer _ a b | .ifPaysCost _ _ _ a b _ => a.durationConditions ++ b.durationConditions
  | .chooseColor _ w u b r g artifacts _ => w.durationConditions ++ u.durationConditions ++
    b.durationConditions ++ r.durationConditions ++ g.durationConditions ++ artifacts.durationConditions
  | _ => []

def State.watchDurations (s : State α) (board : Unit → Board α) (id : StackId) (src : Ref) (p : Player)
    (bodies : List AbilityBody) : State α :=
  let tests := (bodies.flatMap fun b => b.instructions.flatMap Instruction.durationConditions).eraseDups
  let fresh := tests.filterMap fun test =>
    if s.durationWatches.any (fun w => w.item == id && w.condition == test) then none
    else some {item := id, source := src, controller := p, condition := test, held := test.holds (board ()) src p}
  if fresh.isEmpty then s else {s with durationWatches := s.durationWatches ++ fresh}

def State.watchAbility (s : State α) (board : Board α) (a : AbilityInstance α) : State α :=
  s.watchDurations (fun _ => board) (.ability a.id) a.source a.controller a.program.possibleBodies

theorem State.watchAbility_stackAbilities (s : State α) (board : Board α) (a : AbilityInstance α) :
    (s.watchAbility board a).stackAbilities = s.stackAbilities := by
  simp only [watchAbility, watchDurations]
  split <;> rfl

def State.beginDurations [DecidableEq α] (s : State α) (book : Rulebook α) (origin : StackObject α) : State α :=
  let watched := s.watchDurations (fun _ => s.board) origin.id origin.sourceRef origin.controller (origin.bodies book)
  if watched.durationWatches.isEmpty then watched else
    {watched with durationWatches := watched.durationWatches.map fun w =>
      if w.item == origin.id then {w with resolving := true} else w}

def State.endDurations (s : State α) (id : StackId) : State α :=
  if s.durationWatches.isEmpty then s else {s with durationWatches := s.durationWatches.filter (·.item != id)}

def Duration.canBegin (d : Duration) (s : State α) (origin : StackObject α) : Bool :=
  match d with
  | .asLongAs test => test.holds s.board origin.sourceRef origin.controller &&
    !s.durationWatches.any (fun w => w.item == origin.id && w.condition == test && w.ended)
  | _ => true

def Effect.durationHolds (e : Effect α) (b : Board α) : Bool :=
  e.duration.condition?.all fun test => e.resolvedFrom.any fun o => test.holds b o.sourceRef o.controller

def ActiveDamageRule.durationHolds (e : ActiveDamageRule) (b : Board α) : Bool :=
  e.duration.condition?.all (·.holds b e.origin e.controller)

def PlayerProtection.durationHolds (e : PlayerProtection) (b : Board α) : Bool :=
  e.duration.condition?.all (·.holds b e.source e.controller)

private def State.hasDurationItem (s : State α) : StackId → Bool
  | .ability id => s.waiting.any (·.id == id) || s.stackAbilities.any (·.ability.id == id)
  | .spell ref => (s.cards[ref.slot]?).any fun c => !c.ceased && c.generation == ref.generation &&
    c.place.zone c.owner == .stack

private def State.observeDurationWatches (s : State α) (b : Board α) : State α :=
  if s.durationWatches.isEmpty then s else
    {s with durationWatches := s.durationWatches.filterMap fun w =>
      if w.resolving || s.hasDurationItem w.item then some (w.observe (w.condition.holds b w.source w.controller))
      else none}

/-- Test simultaneous expirations on one board. An expiring control or type
change may end another interval or interrupt a waiting ability. Each changing
round permanently removes at least one active characteristic effect. -/
private def State.expireRound (s : State α) : State α :=
  let b := s.board
  {s with
    durationWatches := (s.observeDurationWatches b).durationWatches
    effects := s.effects.filter (·.durationHolds b)
    damageRules := s.damageRules.filter (·.durationHolds b)
    playerProtections := s.playerProtections.filter (·.durationHolds b)}

private def State.expireRounds (s : State α) : Nat → State α
  | 0 => s
  | n+1 =>
    let kept := s.expireRound
    if kept.effects.length == s.effects.length then kept else kept.expireRounds n

def State.expireDurations (s : State α) : State α :=
  if !s.effects.any (·.duration.condition?.isSome) && !s.damageRules.any (·.duration.condition?.isSome) &&
      !s.playerProtections.any (·.duration.condition?.isSome) then
    if s.durationWatches.isEmpty then s else s.observeDurationWatches s.board
  else s.expireRounds (s.effects.length + 1)

private theorem State.expireRounds_subset (s : State α) (n : Nat) :
    (s.expireRounds n).effects ⊆ s.effects := by
  induction n generalizing s with
  | zero => exact List.Subset.refl _
  | succ n ih =>
    unfold expireRounds
    dsimp only
    split
    · exact fun _ h => (List.mem_filter.mp h).1
    · exact List.Subset.trans (ih _) (fun _ h => (List.mem_filter.mp h).1)

theorem State.expireDurations_subset (s : State α) : s.expireDurations.effects ⊆ s.effects := by
  unfold expireDurations
  split
  · split
    · exact List.Subset.refl _
    · unfold observeDurationWatches
      split <;> exact List.Subset.refl _
  · apply expireRounds_subset

/-- All remaining conditional characteristic and damage effects hold on the
final board, including when expiration changes the controller of another source. -/
def State.DurationsHold (s : State α) : Prop :=
  (∀ e ∈ s.effects, e.durationHolds s.board = true) ∧
  (∀ e ∈ s.damageRules, e.durationHolds s.board = true) ∧
  (∀ e ∈ s.playerProtections, e.durationHolds s.board = true)

private theorem State.sameBoard {s t : State α} (cards : s.cards = t.cards)
    (effects : s.effects = t.effects) : s.board = t.board := by
  cases s; cases t
  dsimp only at cards effects
  subst_vars
  rfl

private theorem State.stableRound (s : State α) (stable : s.expireRound.effects.length = s.effects.length) :
    s.expireRound.DurationsHold := by
  have equal : s.expireRound.effects = s.effects := List.filter_sublist.eq_of_length stable
  have board := State.sameBoard (s := s.expireRound) (t := s) rfl equal
  refine ⟨?_,?_,?_⟩ <;> intro e h <;> rw [board] <;> exact (List.mem_filter.mp h).2

private theorem State.expireRounds_valid (s : State α) (n : Nat) (enough : s.effects.length < n) :
    (s.expireRounds n).DurationsHold := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    unfold expireRounds
    dsimp only
    split
    · next h => exact s.stableRound (eq_of_beq h)
    · apply ih
      have le : s.expireRound.effects.length ≤ s.effects.length := List.length_filter_le ..
      rename_i h
      simp only [beq_iff_eq] at h
      omega

private theorem State.unconditional_valid (s : State α)
    (chars : s.effects.any (·.duration.condition?.isSome) = false)
    (damage : s.damageRules.any (·.duration.condition?.isSome) = false)
    (protection : s.playerProtections.any (·.duration.condition?.isSome) = false) : s.DurationsHold := by
  rw [List.any_eq_false] at chars damage protection
  refine ⟨?_,?_,?_⟩
  · intro e mem
    unfold Effect.durationHolds
    cases d : e.duration.condition? with
    | none => rfl
    | some test => simpa [d] using chars e mem
  · intro e mem
    unfold ActiveDamageRule.durationHolds
    cases d : e.duration.condition? with
    | none => rfl
    | some test => simpa [d] using damage e mem
  · intro e mem
    unfold PlayerProtection.durationHolds
    cases d : e.duration.condition? with
    | none => rfl
    | some test => simpa [d] using protection e mem

theorem State.expireDurations_valid (s : State α) : s.expireDurations.DurationsHold := by
  unfold expireDurations
  split
  · next h =>
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
      split
      · exact s.unconditional_valid h.1.1 h.1.2 h.2
      · unfold observeDurationWatches
        split <;> apply State.unconditional_valid <;> first | exact h.1.1 | exact h.1.2 | exact h.2
  · exact s.expireRounds_valid _ (Nat.lt_succ_self _)

end Qedh
