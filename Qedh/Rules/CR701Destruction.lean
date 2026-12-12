import Qedh.Rules.CR603Events
import Qedh.Rules.CR405Stack

namespace Qedh

/-- CR 701.19a,c. Repeated occurrences from a single resolving object are
interchangeable, but each can replace only one destruction. -/
def Card.regenerationChoices (c : Card α) : List ResolutionSubject :=
  if c.regeneration.any (·.1 == .prohibit) then [] else
    (c.regeneration.filterMap fun (rule, creator) => if rule == .protect then some creator else none).eraseDups

def State.addRegeneration (s : State α) (r : Ref) (rule : RegenerationRule) (creator : ResolutionSubject) : State α :=
  s.edit r fun c => if c.place.zone c.owner == .battlefield then
    {c with regeneration := (rule, creator) :: c.regeneration} else c

/-- CR 614.8. Carry out the replacement on the original permanent. A
permanent that is only being attacked keeps its role as a defender. -/
def State.regenerate (s : State α) (r : Ref) (creator : ResolutionSubject) : State α :=
  let combat := if s.attackingCreatures.contains r || s.blockingCreatures.contains r then s.remove [r]
    else s.toCombatState
  let healed := s.edit r fun c =>
    {c with damage := 0, tapped := true, regeneration := c.regeneration.erase (.protect, creator)}
  {healed with toCombatState := combat}

def Object.canBeDestroyed (o : Object α) : Bool :=
  o.zone == .battlefield && !o.values.face.keywords.contains .indestructible

/-- CR 122.1c, 616.1. Shield counters replace destruction by an effect.
Regeneration also applies to destruction by state-based actions. -/
def Card.destructionChoices (c : Card α) (allowRegeneration := true) : List DestructionReplacement :=
  (if c.counters.contains .shield then [.shieldCounter] else []) ++
    (if allowRegeneration then c.regenerationChoices.map DestructionReplacement.regenerate else [])

private def applyDestruction [DecidableEq α] (book : Rulebook α) (s : State α) (r : Ref) :
    Option DestructionReplacement → State α
  | some (.regenerate creator) => recordTaps book s (s.regenerate r creator) [r]
  | some .shieldCounter => changeCounterBatch book s.board s [⟨.object r,.shield,-1,none,false⟩]
  | none => recordDeparture book s.board (s.moveToTop r .graveyard) r

/-- A single destruction event, with the controller's choice when several
replacements apply. An invalid or missing required choice has no successor. -/
def destroyPermanent? [DecidableEq α] (book : Rulebook α) (s : State α) (r : Ref)
    (choice : Option DestructionReplacement := none) (allowRegeneration := true) : Option (State α) := do
  let some o := s.board.lookup r | guard choice.isNone; return s
  unless o.canBeDestroyed do
    guard choice.isNone
    return s
  let options := o.card.destructionChoices allowRegeneration
  match choice, options with
  | some picked, _ =>
    guard (options.contains picked)
    return applyDestruction book s r picked
  | none, [] => return applyDestruction book s r none
  | none, [only] => return applyDestruction book s r only
  | none, _ => none

def destroyPermanent [DecidableEq α] (book : Rulebook α) (s : State α) (r : Ref) : State α :=
  (destroyPermanent? book s r).getD s

def destroyDuringResolution [DecidableEq α] (book : Rulebook α) (s : State α)
    (origin : StackObject α) (r : Ref) (allowRegeneration := true) : State α :=
  match destroyPermanent? book s r none allowRegeneration with
  | some next => next
  | none => match s.board.lookup r with
    | some o => {s with resolutionPrompt := some ⟨o.controllerOrOwner, .destruction r (o.card.destructionChoices allowRegeneration) allowRegeneration, origin, []⟩}
    | none => s

theorem regeneration_expires_on_move (c : Card α) (place : Place) :
    (c.enter place).regeneration = [] := rfl

theorem regeneration_prohibited (c : Card α) (creator : ResolutionSubject) :
    ({c with regeneration := (.prohibit, creator) :: c.regeneration} : Card α).regenerationChoices = [] := rfl

end Qedh
