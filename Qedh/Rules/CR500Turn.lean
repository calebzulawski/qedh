import Qedh.Rules.CR402Hand
import Qedh.Rules.CR502Untap
import Qedh.Rules.CR703TurnActions
import Qedh.StateBased
import Qedh.Rules.CR510Damage
import Qedh.Rules.CR121Draw
import Qedh.Rules.CR505Main

namespace Qedh

/-- CR 703.4q. Both players lose unspent mana at the same step boundary. -/
def State.emptyManaPools (s : State α) : State α := {s with mana := .both []}

/-- Recheck dependent intervals and combat participation before the next turn
action or event sees a characteristic change. No priority is granted. -/
def State.observeBoundary (s : State α) (event : TurnOccurrence) : State α :=
  let kept := s.endAt event
  if kept.effects.length == s.effects.length then kept else s.observeTransition kept

private theorem State.observed_effects_survive (s : State α) (event : TurnOccurrence) :
    (s.observeBoundary event).effects ⊆ (s.endAt event).effects := by
  simp only [observeBoundary]
  split
  · exact List.Subset.refl _
  · exact State.expireDurations_subset _

theorem State.boundary_effects_subset (s : State α) (event : TurnOccurrence) :
    (s.observeBoundary event).effects ⊆ s.effects :=
  fun _ h => ((s.effect_survives_boundary event _).mp (s.observed_effects_survive event h)).1

/-- Every active characteristic effect present after a boundary survived its
deadline. A dependent condition may have expired at the same boundary. -/
theorem State.no_expired_effects (s : State α) (event : TurnOccurrence) (e : Effect α)
    (stillActive : e ∈ (s.observeBoundary event).effects) : e.expires event s.active s.turn = false :=
  ((s.effect_survives_boundary event e).mp (s.observed_effects_survive event stillActive)).2

@[simp] theorem State.beginning_preserves_window (s : State α) (step : TurnStep) (start := StepStart.ordinary) :
    (s.observeBoundary (.begins step start)).window = s.window := by
  simp only [observeBoundary]; split <;> rfl

@[simp] theorem State.beginning_preserves_step (s : State α) (step : TurnStep) (start := StepStart.ordinary) :
    (s.observeBoundary (.begins step start)).step = s.step := by
  simp only [observeBoundary]; split <;> rfl

def State.leaveStep (s : State α) (phaseEnds : Bool) : State α :=
  (s.observeBoundary (.ends s.step phaseEnds)).emptyManaPools

private theorem State.boundary_preserves_turn_facts (s : State α) (event : TurnOccurrence) :
    (s.observeBoundary event).active = s.active ∧ (s.observeBoundary event).turnOrder = s.turnOrder ∧
    (s.observeBoundary event).turn = s.turn ∧
    (s.observeBoundary event).creatureDeathsThisTurn = s.creatureDeathsThisTurn := by
  simp only [observeBoundary]
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem State.boundary_preserves_phase_history (s : State α) (event : TurnOccurrence) :
    (s.observeBoundary event).turnPhases = s.turnPhases := by
  simp only [observeBoundary]
  split <;> rfl

/-- CR 500.5. Upon leaving a step, all its expiring effects have ended and
both players' pools have emptied before the following step begins. -/
theorem State.leave_step_expiration (s : State α) (phaseEnds : Bool) :
    (∀ e ∈ (s.leaveStep phaseEnds).effects, e.expires (.ends s.step phaseEnds) s.active s.turn = false) ∧
    (s.leaveStep phaseEnds).mana = .both [] :=
  ⟨fun e h => s.no_expired_effects (.ends s.step phaseEnds) e h, rfl⟩

/-- Turn boundary, before the untap step's automatic actions. -/
def enterUntap (s : State α) (p : Player) (number : Nat) : State α :=
  let start : State α := {s.emptyManaPools with
    active := p, turn := number, step := .untap, window := .turnAction
    turnPhases := {skipCombats := s.turnPhases.skipCombats}, phasingDone := false
    cards := s.cards.map fun (c : Card α) => {c with combatEffects := c.combatEffects.filter (!·.expiresOnTurn p)}
    drawsThisTurn := .both 0, creatureDeathsThisTurn := 0, landsPlayed := .both 0, passed := false, toCombatState := {}
    spellsCastThisTurn := .both 0, manaSpentCastingThisTurn := .both 0, permanentsToGraveyardThisTurn := 0,
    previousTurnSpellCount := if number > s.turn then some (s.spellsCastThisTurn s.active) else none,
    dayNightChecked := false, turnActivity := {}}
  start.observeBoundary (.begins .untap)

theorem enterUntap_clears_deaths (s : State α) (p : Player) (turn : Nat) :
    (enterUntap s p turn).creatureDeathsThisTurn = 0 := by
  unfold enterUntap
  exact (State.boundary_preserves_turn_facts ..).2.2.2

/-- CR 502.3–4. All untap triggers see the same untapped battlefield. -/
private def untapPermanents [DecidableEq α] (book : Rulebook α) (s : State α) (chosen : List Ref) : State α :=
  let consumed := {s with nextUntapRules := s.nextUntapRules.set s.active []}
  untapObjects book consumed chosen

/-- CR 500.11. After the last cleanup, begin the first turn that survives
replacement. Only an actual turn receives a number and an untap boundary. -/
def startNextTurn (s : State α) : State α :=
  let left := s.leaveStep true
  match s.turnOrder with
  | none => enterUntap left s.active.opponent (s.turn + 1)
  | some r =>
    let (p, next) := r.advance
    enterUntap {left with turnOrder := some next} p (s.turn + 1)

private theorem enterUntap_effects_subset (s : State α) (p : Player) (n : Nat) :
    (enterUntap s p n).effects ⊆ s.effects := by
  unfold enterUntap
  exact State.boundary_effects_subset _ _

private theorem startNextTurn_effects_subset (s : State α) :
    (startNextTurn s).effects ⊆ s.effects := by
  have left : (s.leaveStep true).effects ⊆ s.effects := s.boundary_effects_subset _
  cases h : s.turnOrder with
  | none =>
    simp only [startNextTurn,h]
    exact (enterUntap_effects_subset _ _ _).trans left
  | some r =>
    simp only [startNextTurn,h]
    exact (enterUntap_effects_subset _ _ _).trans left

theorem startNextTurn_scheduled (s : State α) (r : TurnRecord) (h : s.turnOrder = some r) :
    (startNextTurn s).active = r.advance.1 ∧
    (startNextTurn s).turnOrder = some r.advance.2 ∧ (startNextTurn s).turn = s.turn + 1 := by
  simp only [startNextTurn, h, enterUntap]
  exact ⟨(State.boundary_preserves_turn_facts ..).1,
    (State.boundary_preserves_turn_facts ..).2.1, (State.boundary_preserves_turn_facts ..).2.2.1⟩

/-- CR 514.2. One simultaneous change removes damage and expires the
effects and delayed abilities lasting for this turn. -/
def State.cleanupChanges (s : State α) : State α :=
  {s.endAt .cleanup with
    cards := s.cards.map fun c => { c with damage := 0, regeneration := [], combatEffects := c.combatEffects.filter (!·.expiresAtCleanup) }
    window := .priority s.active}

/-- Every card has its damage removed in the same update that ends temporary
continuous effects and damage rules, before the next state-based check. -/
theorem State.damage_and_effects_end (s : State α) :
    (∀ c ∈ s.cleanupChanges.cards, c.damage = 0) ∧
    s.cleanupChanges.effects = (s.endAt .cleanup).effects ∧
    s.cleanupChanges.damageRules = (s.endAt .cleanup).damageRules ∧
    s.cleanupChanges.delayedAbilities = (s.endAt .cleanup).delayedAbilities := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro c h
  obtain ⟨old, _, rfl⟩ := List.mem_map.mp h
  rfl

/-- CR 514.3. A cleanup needing state-based actions or waiting triggers
opens priority and will be followed by another cleanup. -/
def finishCleanup [DecidableEq α] (s : State α) (book : Rulebook α := .empty) : State α :=
  let cleaned := s.observeGameTransition s.cleanupChanges book
  if (pending cleaned book).isEmpty && cleaned.waiting.isEmpty then
    (startNextTurn cleaned.finishStateBasedCheck).untapBeginnings book
  else cleaned

def beginCleanupActions [DecidableEq α] (s : State α) (book : Rulebook α) : State α :=
  if s.board.excessHandCards book s.active (s.baseMaximumHandSize s.active) > 0 then {s with window := .turnAction}
  else finishCleanup s book

/-- Removing an end-of-turn effect can also break a conditional duration. -/
theorem finishCleanup_effects [DecidableEq α] (s : State α) (book : Rulebook α := .empty) :
    (finishCleanup s book).effects ⊆ s.effects.filter (·.duration != .untilEndOfTurn) := by
  have atCleanup : (s.endAt .cleanup).effects ⊆ s.effects.filter (·.duration != .untilEndOfTurn) := by
    intro e h
    obtain ⟨mem,alive⟩ := (s.effect_survives_boundary .cleanup e).mp h
    apply List.mem_filter.mpr
    refine ⟨mem,?_⟩
    by_cases temp : e.duration = .untilEndOfTurn
    · simp [Effect.expires,temp,Duration.expires] at alive
    · simp [temp]
  apply List.Subset.trans _ atCleanup
  unfold finishCleanup
  dsimp only
  split
  · apply (State.untapBeginnings_effects_subset _ _).trans
    apply (startNextTurn_effects_subset _).trans
    exact State.observeGameTransition_effects_subset s s.cleanupChanges book
  · exact State.observeGameTransition_effects_subset s s.cleanupChanges book

/-- CR 500.1. The ordinary successor, including the first-turn draw
exception, an empty combat, and an additional combat damage step. -/
def TurnStep.following (firstTurn fought firstStrike : Bool) : TurnStep → TurnStep
  | .untap => .upkeep
  | .upkeep => if firstTurn then .precombatMain else .draw
  | .draw => .precombatMain
  | .precombatMain => .beginCombat
  | .beginCombat => .attackers
  | .attackers => if fought then .blockers else .endCombat
  | .blockers => if firstStrike then .firstDamage else .damage
  | .firstDamage => .damage
  | .damage => .endCombat
  | .endCombat => .postcombatMain
  | .postcombatMain => .endStep
  | .endStep | .cleanup => .cleanup

/-- The actual step transition traverses all five phases in order even
when no creatures attack. The cleanup procedure decides when the turn ends. -/
theorem TurnStep.ordinary_order (firstTurn fought firstStrike : Bool) :
    let beginning : List TurnStep := [.untap, .upkeep] ++ (if firstTurn then [] else [.draw])
    let combat : List TurnStep := [.beginCombat, .attackers] ++
      (if fought then [.blockers] ++ (if firstStrike then [.firstDamage] else []) ++ [.damage] else []) ++ [.endCombat]
    let turn := beginning ++ [.precombatMain] ++ combat ++ [.postcombatMain, .endStep, .cleanup]
    turn.dropLast.map (TurnStep.following firstTurn fought firstStrike) = turn.tail := by
  cases firstTurn <;> cases fought <;> cases firstStrike <;> decide

/-- CR 505.2. At a main phase only the phase beginning can trigger. -/
theorem TurnBoundary.main_has_no_step (wanted : TurnStep) :
    (TurnBoundary.step wanted).matches .precombatMain = false ∧
    (TurnBoundary.step wanted).matches .postcombatMain = false := by
  cases wanted <;> decide

/-- Enter the step with its normal turn-based procedure. Untap phases
permanents before exposing its simultaneous untap choice. -/
def beginScheduledActions [DecidableEq α] (book : Rulebook α) (s : State α) (step : TurnStep) : State α := Id.run do
  if step == .untap then return ({s with window := .turnAction} : State α).untapBeginnings book
  let prior := if step == .upkeep then s.turnPhases.completedUpkeeps step else 0
  let s := if step == .upkeep then
    {s with upkeepsStarted := s.upkeepsStarted.set s.active (s.upkeepsStarted s.active + 1)} else s
  let next := recordEvent book s (.stepBegan s.active step s.turnPhases.stepStart prior)
  match step.turnProcedure? with
  | some .declareAttackers | some .declareBlockers | some .combatDamage => return {next with window := .turnAction}
  | some .draw =>
    let drew := next.draw s.active book
    return if drew.drawChoice.isSome then {drew with window := .turnAction} else drew
  | some .cleanup => return beginCleanupActions next book
  | _ => return if step == .precombatMain then next.addMainPhaseLore book else next

/-- Enter an upkeep directly from a supplied position, using the same
beginning event and checkpoint as a scheduled upkeep. -/
def beginUpkeep [DecidableEq α] (book : Rulebook α) (s : State α) : State α :=
  let left := (s.leaveStep false).observeStateTriggers book
  let next := {left with step := .upkeep, passed := false, window := .priority s.active}
  beginScheduledActions book (next.observeBoundary (.begins .upkeep next.turnPhases.stepStart)) .upkeep

def advanceFromStep [DecidableEq α] (s : State α) (book : Rulebook α) : State α := Id.run do
  let ordinary := s.step.following (s.turn == 1) s.hadAttackers false
  let (step, phases) := s.currentTurnPhases.advance s.active s.step ordinary s.skippedBlockers
  let phases := phases.recordStepEnd s.turnPhases s.step
  let left := (s.leaveStep (s.turnPhases.phaseEnds s.step ordinary)).observeStateTriggers book
  let next : State α := {left with
    step, turnPhases := phases, phasingDone := false
    dayNightChecked := if step == .untap then false else s.dayNightChecked
    skippedBlockers := s.skippedBlockers || (s.step == TurnStep.attackers && step == TurnStep.endCombat)
    passed := false, window := .priority s.active}
  let next := if s.step == .endCombat || step == .beginCombat || step == .postcombatMain then
    {next with toCombatState := {}} else next
  let next := next.observeBoundary (.begins step phases.stepStart)
  -- CR 510.4 checks for first strike as damage begins, after timed grants expire.
  let (step, next) := if s.step != .blockers then (step, next)
    else if (firstStrikeGroup next).isEmpty then (step, {next with firstStrikers := []})
    else
      let early := ({next with step := .firstDamage} : State α).observeBoundary (.begins .firstDamage)
      (TurnStep.firstDamage, {early with firstStrikers := firstStrikeGroup early})
  return beginScheduledActions book next step

private def completeUntap [DecidableEq α] (book : Rulebook α) (s : State α) (chosen : List Ref) : State α :=
  advanceFromStep (untapPermanents book (s.untapBeginnings book) chosen) book

def finishUntap? [DecidableEq α] (book : Rulebook α) (s : State α) : Option (State α) := do
  let .openWindow .turnAction := s.procedure | none
  guard (s.step == .untap)
  return completeUntap book s (← (s.untapOffer book).forced?)

/-- CR 502.3. The active player chooses a legal simultaneous set. A rejected
choice preserves the pending restrictions and all pre-untap objects. -/
def chooseUntap? [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player)
    (chosen : List Ref) : Option (State α) := do
  let .openWindow .turnAction := s.procedure | none
  guard (s.step == .untap && p == s.active)
  guard ((s.untapOffer book).Legal chosen)
  return completeUntap book s chosen

theorem chooseUntap_iff [DecidableEq α] (book : Rulebook α) (s : State α) (p : Player) (rs : List Ref) :
    (chooseUntap? book s p rs).isSome = true ↔ s.procedure = .openWindow .turnAction ∧
      s.step = .untap ∧ p = s.active ∧ (s.untapOffer book).Legal rs := by
  unfold chooseUntap?
  cases proc : s.procedure <;> simp [guard, failure]
  rename_i w
  cases w <;> simp
  split <;> split <;> simp_all

/-- A forced untap completes immediately. A real choice remains at the untap
step, before any player receives priority. -/
def beginTurn [DecidableEq α] (s : State α) (p : Player) (number : Nat) (book : Rulebook α := .empty) : State α :=
  let start := (enterUntap s p number).untapBeginnings book
  (finishUntap? book start).getD start

/-- CR 500–514. An empty-stack round of priority passes advances to the
next scheduled step. Untap requires its simultaneous action first. -/
def advanceStep [DecidableEq α] (s : State α) (book : Rulebook α := .empty) : State α :=
  if s.step == .untap then
    (finishUntap? book s).getD s
  else advanceFromStep s book

end Qedh
