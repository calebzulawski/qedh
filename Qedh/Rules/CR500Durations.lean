import Qedh.Rules.CR405Stack

namespace Qedh

/-- CR 500.4–5. A real step can end without its enclosing phase ending.
Two consecutive phases of the same kind still have a boundary between them. -/
inductive TurnOccurrence
  | begins (step : TurnStep) (start : StepStart := .ordinary)
  | ends (step : TurnStep) (phaseEnds : Bool)
  | cleanup
  deriving DecidableEq, Repr

def ExpirationPoint.matches : ExpirationPoint → TurnOccurrence → Bool
  | .begins b, .begins step start => b.matches step start
  | .ends (.phase phase), .ends step phaseEnds => phaseEnds && step.phase == phase
  | .ends (.step wanted), .ends step _ => (TurnBoundary.step wanted).matches step
  | .ends .turn, .ends .cleanup true => true
  | .cleanup, .cleanup => true
  | _, _ => false

def DurationEndpoint.bindTurn (e : DurationEndpoint) (now : Nat) : DurationEndpoint :=
  match e.turn with
  | .later => {e with turn := .after now}
  | _ => e

def Duration.bindTurn (d : Duration) (now : Nat) : Duration :=
  match d with | .until e => .until (e.bindTurn now) | _ => d

def DelayedLifetime.bindTurn (d : DelayedLifetime) (now : Nat) : DelayedLifetime :=
  match d with | .until e => .until (e.bindTurn now) | _ => d

def DurationEndpoint.matches (e : DurationEndpoint) (event : TurnOccurrence) (active : Player)
    (turn : Nat) (controller : Option Player) : Bool :=
  e.point.matches event && (e.players == .everyone || controller.any (fun p => e.players.includes p active)) &&
    match e.turn with | .any => true | .after creation => turn > creation | .later => false

def Duration.expires (d : Duration) (event : TurnOccurrence) (active : Player) (turn : Nat)
    (controller : Option Player) : Bool :=
  match d with
  | .untilEndOfTurn => event == .cleanup
  | .until e => e.matches event active turn controller
  | .indefinite | .asLongAs _ => false

def DelayedLifetime.expires (d : DelayedLifetime) (event : TurnOccurrence) (active : Player)
    (turn : Nat) (controller : Player) : Bool :=
  match d with
  | .thisTurn => event == .cleanup
  | .until e => e.matches event active turn (some controller)
  | .once => false

def Effect.expires (e : Effect α) (event : TurnOccurrence) (p : Player) (turn : Nat) :=
  e.duration.expires event p turn (e.resolvedFrom.map StackObject.controller)

def State.endAt (s : State α) (event : TurnOccurrence) : State α :=
  {s with
    effects := s.effects.filter (!·.expires event s.active s.turn)
    damageRules := s.damageRules.filter fun r => !r.duration.expires event s.active s.turn (some r.controller)
    playerProtections := s.playerProtections.filter fun r => !r.duration.expires event s.active s.turn (some r.controller)
    delayedAbilities := s.delayedAbilities.filter fun d => !d.lifetime.expires event s.active s.turn d.controller}

theorem State.effect_survives_boundary (s : State α) (event : TurnOccurrence) (e : Effect α) :
    e ∈ (s.endAt event).effects ↔ e ∈ s.effects ∧ e.expires event s.active s.turn = false := by
  simp [endAt]

theorem State.damage_rule_survives_boundary (s : State α) (event : TurnOccurrence) (rule : ActiveDamageRule) :
    rule ∈ (s.endAt event).damageRules ↔ rule ∈ s.damageRules ∧
      rule.duration.expires event s.active s.turn (some rule.controller) = false := by
  simp [endAt]

theorem State.delayed_ability_survives_boundary (s : State α) (event : TurnOccurrence) (d : DelayedAbility α) :
    d ∈ (s.endAt event).delayedAbilities ↔ d ∈ s.delayedAbilities ∧
      d.lifetime.expires event s.active s.turn d.controller = false := by
  simp [endAt]

theorem Duration.next_turn_begins (event : TurnOccurrence) (active controller : Player) (turn : Nat) :
    untilYourNextTurn.expires event active turn (some controller) = true ↔
      event = .begins .untap ∧ active = controller := by
  change untilYourNextTurn.expires event active 0 (some controller) = true ↔ _
  cases event with
  | begins step start => cases start <;> cases step <;> cases active <;> cases controller <;> decide
  | ends step closes => cases active <;> cases controller <;> simp [untilYourNextTurn, expires,
      DurationEndpoint.yourNextTurn, DurationEndpoint.matches, ExpirationPoint.matches]
  | cleanup => cases active <;> cases controller <;> decide

theorem Duration.end_of_combat_iff (event : TurnOccurrence) (p : Player) (turn : Nat) (c : Option Player) :
    untilEndOfCombat.expires event p turn c = true ↔
      ∃ s, event = .ends s true ∧ s.phase = .combat := by
  cases event with
  | begins s => simp [untilEndOfCombat, expires, DurationEndpoint.matches, ExpirationPoint.matches]
  | ends s closing => cases closing <;> simp [untilEndOfCombat, expires, DurationEndpoint.matches, ExpirationPoint.matches]
  | cleanup => simp [untilEndOfCombat, expires, DurationEndpoint.matches, ExpirationPoint.matches]

end Qedh
