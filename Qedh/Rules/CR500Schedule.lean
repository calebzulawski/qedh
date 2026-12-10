import Qedh.Rules.CR102Players
import Qedh.Rules.CR614Skip

namespace Qedh

/-- The first combat's outcome remains relevant to a timing restriction later in the turn. -/
inductive FinishedCombat | skipped | played (blockersStep : Bool) | unrecordedBlocks
  | endedEarly (lastStep : TurnStep) (skippedBlockers : Bool)
  deriving DecidableEq, Repr

structure MiddlePhasePlan where
  mainsBegun : Nat
  upcoming : List ScheduledPhase
  deriving DecidableEq, Repr

def MiddlePhasePlan.ordinary (phase : Phase) : MiddlePhasePlan :=
  match phase with
  | .beginning => ⟨0,[.main,.combat,.main]⟩
  | .precombatMain => ⟨1,[.combat,.main]⟩
  | .combat => ⟨1,[.main]⟩
  | .postcombatMain | .ending => ⟨2,[]⟩

structure BeginningProgress where
  remaining : List BeginningStep
  start : StepStart
  deriving DecidableEq, Repr

structure TurnPhases where
  plan : Option MiddlePhasePlan := none
  firstCombat : Option FinishedCombat := none
  skipCombats : PerPlayer Nat := .both 0
  beginning : Option BeginningProgress := none
  upkeepsEnded : Option Nat := none
  deriving DecidableEq, Repr

/-- CR 503.2. An arbitrary ordinary starting position can infer the first
completed upkeep from its step. Actual play records each upkeep as it ends. -/
def TurnPhases.completedUpkeeps (t : TurnPhases) (step : TurnStep) : Nat :=
  t.upkeepsEnded.getD (if step == .untap || step == .upkeep then 0 else 1)

def TurnPhases.recordStepEnd (next previous : TurnPhases) (step : TurnStep) : TurnPhases :=
  {next with upkeepsEnded := some (previous.completedUpkeeps step + if step == .upkeep then 1 else 0)}

theorem TurnPhases.after_first_upkeep (next previous : TurnPhases) (atStep : TurnStep) :
    0 < (next.recordStepEnd previous .upkeep).completedUpkeeps atStep := by
  simp [recordStepEnd, completedUpkeeps]

/-- CR 505.1a/b. Main phases are numbered from one within the current turn. -/
def TurnPhases.mainPhaseNumber? (t : TurnPhases) (phase : Phase) : Option Nat :=
  match phase with
  | .precombatMain | .postcombatMain => some (t.plan.getD (.ordinary phase)).mainsBegun
  | _ => none

/-- Phase labels still reachable in a modified turn, accounting for skips and
for the first main phase receiving the precombat name. -/
def MiddlePhasePlan.includesPhase (plan : MiddlePhasePlan) (skips : Nat) (wanted : Phase) : Bool :=
  let rec visit (mainsBegun : Nat) (remainingSkips : Nat) : List ScheduledPhase → Bool
    | [] => false
    | .main :: rest =>
      wanted == (if mainsBegun == 0 then .precombatMain else .postcombatMain) || visit (mainsBegun + 1) remainingSkips rest
    | .combat :: rest =>
      (remainingSkips == 0 && wanted == .combat) || visit mainsBegun (remainingSkips - 1) rest
    | .beginning .. :: rest => wanted == .beginning || visit mainsBegun remainingSkips rest
  visit plan.mainsBegun skips plan.upcoming

/-- CR 500.8, 500.10a. The newest grant after this phase goes first. -/
def TurnPhases.insert (t : TurnPhases) (phase : Phase) (active recipient : Player)
    (extras : List MiddlePhase) : TurnPhases :=
  if recipient != active || phase == .ending || extras.isEmpty then t else
    let plan := t.plan.getD (.ordinary phase)
    {t with plan := some {plan with upcoming := extras ++ plan.upcoming}}

def TurnPhases.skipNext (t : TurnPhases) (who : Player) : TurnPhases :=
  {t with skipCombats := t.skipCombats.set who (t.skipCombats who + 1)}

/-- CR 500.11. Consume one skip per omitted combat. Only phases actually begun
can produce a beginning trigger, grant priority or empty mana pools. -/
private def TurnPhases.takePhase (t : TurnPhases) (p : Player) (mainsBegun : Nat) :
    List ScheduledPhase → TurnStep × TurnPhases
  | [] => (.endStep, {t with plan := some ⟨mainsBegun,[]⟩})
  | .main :: rest =>
    (if mainsBegun == 0 then .precombatMain else .postcombatMain,
      {t with plan := some ⟨mainsBegun + 1,rest⟩})
  | .beginning first steps :: rest =>
    (first.position, {t with plan := some ⟨mainsBegun,rest⟩, beginning := some ⟨steps,.addedPhase⟩})
  | .combat :: rest =>
    match replaceSkipped TurnStep.beginCombat (t.skipCombats p) with
    | .occurs step => (step, {t with plan := some ⟨mainsBegun,rest⟩})
    | .skipped remaining =>
      let next := {t with firstCombat := t.firstCombat.orElse fun _ => some .skipped,
                          skipCombats := t.skipCombats.set p remaining}
      next.takePhase p mainsBegun rest

def TurnPhases.advance (t : TurnPhases) (p : Player) (fromStep ordinaryNext : TurnStep)
    (skippedBlockers : Bool) : TurnStep × TurnPhases := Id.run do
  if let some progress := t.beginning then
    match progress.remaining with
    | step :: rest => return (step.position, {t with beginning := some ⟨rest,.withinPhase⟩})
    | [] =>
      let plan := t.plan.getD (.ordinary fromStep.phase)
      return ({t with beginning := none} : TurnPhases).takePhase p plan.mainsBegun plan.upcoming
  if fromStep.phase == ordinaryNext.phase then return (ordinaryNext,t)
  let t := if fromStep == .endCombat then
    {t with firstCombat := t.firstCombat.orElse fun _ => some (.played !skippedBlockers)} else t
  if t.plan.isNone && t.skipCombats p == 0 then return (ordinaryNext,t)
  let plan := t.plan.getD (.ordinary fromStep.phase)
  return t.takePhase p plan.mainsBegun plan.upcoming

theorem TurnPhases.ordinary_successor (t : TurnPhases) (p : Player) (fromStep next : TurnStep)
    (skipped : Bool) (plan : t.plan = none) (skips : t.skipCombats p = 0) (steps : t.beginning = none) :
    (t.advance p fromStep next skipped).1 = next := by
  by_cases endCombat : fromStep = .endCombat
  · subst fromStep
    by_cases same : TurnStep.endCombat.phase = next.phase <;> simp [advance, same, plan, skips, steps]
  · by_cases same : fromStep.phase = next.phase <;> simp [advance, same, endCombat, plan, skips, steps]

def TurnPhases.stepStart (t : TurnPhases) : StepStart :=
  (t.beginning.map BeginningProgress.start).getD .ordinary

def TurnPhases.phaseEnds (t : TurnPhases) (fromStep ordinaryNext : TurnStep) : Bool :=
  (t.beginning.map (·.remaining.isEmpty)).getD (fromStep.phase != ordinaryNext.phase)

private def insertAtNext? [DecidableEq α] (wanted : α) (added : List α) (before : Bool) :
    List α → Option (List α)
  | [] => none
  | step :: rest =>
    if step = wanted then some (if before then added ++ step :: rest else step :: (added ++ rest))
    else (insertAtNext? wanted added before rest).map (step :: ·)

/-- CR 500.9. Insert in this phase at the specified occurrence. A missing
future anchor makes the instruction inapplicable. -/
def StepInsertion.apply? [DecidableEq α] (where_ : StepInsertion α) (added remaining : List α) :
    Option (List α) :=
  match where_ with
  | .afterCurrent => some (added ++ remaining)
  | .beforeNext wanted => insertAtNext? wanted added true remaining
  | .afterNext wanted => insertAtNext? wanted added false remaining

theorem StepInsertion.around_next [DecidableEq α] (wanted : α) (earlier added rest : List α)
    (next : wanted ∉ earlier) :
    (StepInsertion.beforeNext wanted).apply? added (earlier ++ wanted :: rest) =
        some (earlier ++ added ++ wanted :: rest) ∧
    (StepInsertion.afterNext wanted).apply? added (earlier ++ wanted :: rest) =
        some (earlier ++ wanted :: (added ++ rest)) := by
  induction earlier with
  | nil => simp [apply?, insertAtNext?]
  | cons head tail ih =>
    have other : head ≠ wanted := fun h => next (h ▸ List.mem_cons_self)
    have later : wanted ∉ tail := fun h => next (List.mem_cons_of_mem _ h)
    obtain ⟨before, after_⟩ := ih later
    simp only [apply?] at before after_ ⊢
    simp [insertAtNext?, other, before, after_, List.append_assoc]

theorem StepInsertion.newest_first (first later rest : List α) [DecidableEq α] :
    ((StepInsertion.afterCurrent.apply? first rest).bind (StepInsertion.afterCurrent.apply? later)) =
      some (later ++ first ++ rest) := by simp [apply?, List.append_assoc]

def TurnPhases.insertBeginningSteps (t : TurnPhases) (current : TurnStep) (firstTurn : Bool)
    (active recipient : Player) (where_ : StepInsertion BeginningStep) (added : List BeginningStep) : TurnPhases := Id.run do
  if recipient != active || current.phase != .beginning || added.isEmpty then return t
  let ordinary := match current with
    | .untap => [.upkeep] ++ (if firstTurn then [] else [.draw])
    | .upkeep => if firstTurn then [] else [.draw]
    | _ => []
  let steps := (t.beginning.map BeginningProgress.remaining).getD ordinary
  let some rest := where_.apply? added steps | return t
  return {t with beginning := some ⟨rest,t.stepStart⟩}

theorem TurnPhases.other_player_gets_no_steps (t : TurnPhases) (current : TurnStep) (firstTurn : Bool)
    (active recipient : Player) (other : recipient ≠ active) (point : StepInsertion BeginningStep)
    (steps : List BeginningStep) : t.insertBeginningSteps current firstTurn active recipient point steps = t := by
  simp [insertBeginningSteps, other]

theorem TurnPhases.other_player_gets_no_phases (t : TurnPhases) (phase : Phase) (p q : Player)
    (other : p ≠ q) (xs : List MiddlePhase) : t.insert phase p q xs = t := by
  simp [insert, Ne.symm other]

theorem TurnPhases.newest_phases_first (t : TurnPhases) (phase : Phase) (p : Player)
    (a b : MiddlePhase) (as bs : List MiddlePhase) (ongoing : phase ≠ .ending) :
    ((t.insert phase p p (a :: as)).insert phase p p (b :: bs)).plan =
      let original := t.plan.getD (.ordinary phase)
      some {original with upcoming := (b :: bs) ++ (a :: as) ++ original.upcoming} := by
  simp [insert, ongoing, List.append_assoc]

structure ScheduledTurn where
  player : Player
  extra : Bool := false
  deriving DecidableEq, Repr

/-- A finite prefix followed by the ordinary alternating duel turns. -/
structure TurnSchedule where
  queued : List ScheduledTurn := []
  nextRegular : Player
  deriving DecidableEq, Repr

def TurnSchedule.take (q : TurnSchedule) : ScheduledTurn × TurnSchedule :=
  match q.queued with
  | [] => (⟨q.nextRegular, false⟩, ⟨[], q.nextRegular.opponent⟩)
  | t :: rest => (t, {q with queued := rest})

/-- CR 500.7. Zero inserts directly after this turn. A positive offset
counts already scheduled turns before the insertion, including extra turns. -/
def TurnSchedule.insertExtras (q : TurnSchedule) (players : List Player) : Nat → TurnSchedule
  | 0 => {q with queued := players.map (⟨·, true⟩) ++ q.queued}
  | n + 1 =>
    let (before, tail) := q.take
    let later := tail.insertExtras players n
    {later with queued := before :: later.queued}

/-- Order of play is the reverse of the order in which turns were awarded. -/
def extraTurnRecipients (active : Player) (recipients : List Player) (count : Nat) : List Player :=
  ((duelSeating.apnap active).filter recipients.contains).reverse.flatMap (List.replicate count)

theorem TurnSchedule.newest_first (q : TurnSchedule) (p : Player) (others : List Player) :
    (q.insertExtras (p :: others) 0).take = (⟨p, true⟩, q.insertExtras others 0) := rfl

theorem TurnSchedule.after_specified (q : TurnSchedule) (players : List Player) (n : Nat) :
    (q.insertExtras players (n + 1)).take = (q.take.1, q.take.2.insertExtras players n) := rfl

theorem extraTurnRecipients_both (active : Player) (n : Nat) :
    extraTurnRecipients active [.one, .two] n =
      List.replicate n active.opponent ++ List.replicate n active := by
  cases active <;> simp [extraTurnRecipients, duel_order, Player.opponent]

/-- Record the history and the pending turns once the order departs from
ordinary alternation. Counts include the turn already in progress. -/
structure TurnRecord where
  schedule : TurnSchedule
  taken : PerPlayer Nat
  extra : Bool := false
  skips : PerPlayer Nat := .both 0
  deriving DecidableEq, Repr

def TurnRecord.alternating (active : Player) (turn : Nat) : TurnRecord :=
  {schedule := ⟨[], active.opponent⟩, taken := (PerPlayer.both (turn / 2)).set active ((turn + 1) / 2)}

private def TurnSchedule.consumeSkips (q : TurnSchedule) (skips : PerPlayer Nat) :
    Nat → ScheduledTurn × TurnSchedule × PerPlayer Nat
  | 0 => (q.take.1, q.take.2, skips)
  | n + 1 =>
    match replaceSkipped q.take.1 (skips q.take.1.player) with
    | .occurs turn => (turn, q.take.2, skips)
    | .skipped remaining => q.take.2.consumeSkips (skips.set q.take.1.player remaining) n

/-- CR 500.11, 614.10a. Each skip replaces one would-be turn of its player,
including an extra turn. A finite number of skips can discard at most that
many candidates before the next actual turn. -/
def TurnSchedule.takeUnskipped (q : TurnSchedule) (skips : PerPlayer Nat) :
    ScheduledTurn × TurnSchedule × PerPlayer Nat :=
  q.consumeSkips skips (skips.one + skips.two)

theorem TurnSchedule.play_when_due (q : TurnSchedule) (skips : PerPlayer Nat)
    (due : skips q.take.1.player = 0) :
    q.takeUnskipped skips = (q.take.1, q.take.2, skips) := by
  unfold takeUnskipped
  cases skips.one + skips.two <;> simp [consumeSkips, due, replaceSkipped]

theorem TurnSchedule.skip_one_occurrence (q : TurnSchedule) (skips : PerPlayer Nat)
    (skip : skips q.take.1.player ≠ 0) :
    q.takeUnskipped skips =
      q.take.2.takeUnskipped (skips.set q.take.1.player (skips q.take.1.player - 1)) := by
  obtain ⟨remaining, count⟩ := Nat.exists_eq_succ_of_ne_zero skip
  let rest := skips.set q.take.1.player remaining
  have total : skips.one + skips.two = (rest.one + rest.two) + 1 := by
    cases player : q.take.1.player <;> simp_all [rest, PerPlayer.set, PerPlayer.get] <;> omega
  unfold takeUnskipped
  rw [total, consumeSkips, count]
  rfl

@[simp] theorem TurnSchedule.take_without_skips (q : TurnSchedule) :
    q.takeUnskipped (.both 0) = (q.take.1, q.take.2, .both 0) :=
  q.play_when_due _ (by cases q.take.1.player <;> rfl)

def TurnRecord.advance (r : TurnRecord) : Player × TurnRecord :=
  let (t, rest, skips) := r.schedule.takeUnskipped r.skips
  (t.player, ⟨rest, r.taken.set t.player (r.taken t.player + 1), t.extra, skips⟩)

theorem TurnRecord.resume_regular (p next : Player) (taken : PerPlayer Nat) :
    (({schedule := ⟨[⟨p, true⟩], next⟩, taken} : TurnRecord).advance.2.advance).1 = next := by
  simp [advance, TurnSchedule.take]

end Qedh
