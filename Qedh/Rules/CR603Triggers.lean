import Qedh.Rules.CR601Divisions
import Qedh.Rules.CR614Entry
import Qedh.Rules.CR405Placement
import Qedh.Proposal
import Qedh.Rules.CR603Events
import Qedh.Rules.CR115TargetEvents
import Qedh.Rules.CR704StateBased

namespace Qedh

structure TriggerChoice where
  withOccurrence ::
  id : Nat
  targets : List Target := []
  modes : Option (List Nat) := none
  occurrence : Option Nat := none
  targetCounts : List Nat := []
  divisions : List TargetDivision := []
  deriving DecidableEq, Repr

@[match_pattern] abbrev TriggerChoice.mk (id : Nat) (targets : List Target) (modes : Option (List Nat))
    (occurrence : Option Nat := none) (targetCounts : List Nat := []) (divisions : List TargetDivision := []) : TriggerChoice := ⟨id, targets, modes, occurrence, targetCounts, divisions⟩

def TriggerChoice.plain (id : Nat) (targets : List Target := []) : TriggerChoice := ⟨id,targets,none,none,[],[]⟩

/-- Each candidate is considered on the stack with its own captured modes.
An explicitly permitted choice of zero modes removes a modal trigger. -/
def AbilityProgram.triggerSelections : AbilityProgram → List (Option (List Nat) × AbilityProgram)
  | .fixed b => [(none,.fixed b)]
  | .awaitingModes m => m.selections.map fun xs => (some xs,.chosenModes m xs)
  | .chosenModes .. => []

def State.triggerHasTargets (s : State α) (a : AbilityInstance α) (program : AbilityProgram) : Bool :=
  (program.bodies?).any fun bodies =>
    let stacked := s.pushAbility {a with program} []
    (divisionBudgets? stacked (.ability ⟨{a with program}, [], 0, []⟩) bodies).any (fun ds =>
      ds.all fun (range,total) => range.minimum ≤ total) &&
      (TargetSchema.ofBodies bodies).hasAssignment stacked.targetContext (.ability a.id)

/-- CR 603.3c/d. Omitting a required choice is permitted exactly when
all the available nonempty modal selections lack a legal target assignment. -/
def State.canOmitTrigger (s : State α) (a : AbilityInstance α) : Bool :=
  !a.program.triggerSelections.any fun (choice,program) =>
    choice != some [] && s.triggerHasTargets a program

theorem State.canOmitTrigger_iff (s : State α) (a : AbilityInstance α) :
    s.canOmitTrigger a = true ↔ ∀ pair ∈ a.program.triggerSelections,
      pair.1 ≠ some [] → s.triggerHasTargets a pair.2 = false := by
  simp [canOmitTrigger]

/-- Supply an occurrence exactly when the one-shot registration observed more
than one simultaneous match. The selected event supplies the resolving operands. -/
def AbilityInstance.chooseOccurrence? (a : AbilityInstance α) (choice : Option Nat) : Option (AbilityInstance α) := do
  match a.delayed, a.origin with
  | some d, .trigger condition first test =>
    if d.alternatives.isEmpty then
      guard choice.isNone
      return a
    let index ← choice
    let event ← (first :: d.alternatives)[index]?
    return {a with origin := .trigger condition event test, delayed := some {d with alternatives := []}}
  | _, _ => guard choice.isNone; return a

def State.putTrigger? (s : State α) (a : AbilityInstance α) (choice : TriggerChoice) : Option (State α) := do
  guard (choice.id == a.id)
  let a ← a.chooseOccurrence? choice.occurrence
  let a := if a.delayed.isSome then a else {a with sourceFaceChanges := s.faceChangeCount a.source}
  if let some program := a.program.announce? choice.modes then
    if choice.modes == some [] then
      guard (choice.targets.isEmpty && choice.targetCounts.isEmpty && choice.divisions.isEmpty)
      return s.endDurations (.ability a.id)
    let bodies ← program.bodies?
    let revealed := a.origin.revealedCard?.toList
    let proposed := s.pushAbility {a with program} choice.targets revealed
    if let some counts := (TargetSchema.ofBodies bodies).checkedCounts? proposed.targetContext (.ability a.id) choice.targets choice.targetCounts then
      let ability := {a with program, targetCounts := counts, divisions := choice.divisions}
      let stacked := s.pushAbility ability choice.targets revealed
      guard (divisionsFit stacked (.ability ⟨ability, choice.targets, 0, revealed⟩) bodies counts choice.divisions)
      if choice.modes.isNone || stacked.durationWatches.isEmpty then return stacked
      let retained := bodies.flatMap fun body => body.instructions.flatMap Instruction.durationConditions
      let watches := stacked.durationWatches.filter fun w => w.item != .ability a.id || retained.contains w.condition
      return {stacked with durationWatches := watches}
  guard (choice.targets.isEmpty && choice.targetCounts.isEmpty && choice.divisions.isEmpty && choice.modes.isNone && s.canOmitTrigger a)
  return s.endDurations (.ability a.id)

/-- CR 117.5, 603.3b–d. The controller orders waiting triggers bottom first.
Earlier placements can supply targets for a later mode in that same batch. -/
def stackTriggers? [DecidableEq α] (s : State α) (p : Player) (choices : List TriggerChoice) (book : Rulebook α := .empty) : Option (State α) := do
  let .stackTriggers due ← s.priorityCheckpoint? book | none
  guard (due == p)
  let (mine, later) := s.triggersToPlace.partition (·.controller == p)
  let ids := mine.map AbilityInstance.id
  guard (StackPlacement.validOrder ids (choices.map TriggerChoice.id))
  let checkpoint := if s.continuingTriggerBatch.isEmpty then s.finishStateBasedCheck else s
  let starting := {checkpoint with placingTriggerIds := later.map AbilityInstance.id}
  choices.foldlM (init := starting) fun st choice => do
    let a ← mine.find? (·.id == choice.id)
    let next ← st.putTrigger? a choice
    let next := {next with waiting := next.waiting.filter (·.id != a.id)}
    if choice.targets.isEmpty then return next
    let some entry := next.stackAbilities.head? | none
    return recordTargetAcquisitions book next (StackObject.ability entry).spellOrAbilityInfo

end Qedh
