import Qedh.Rules.CR601Divisions
import Qedh.Rules.CR614Entry
import Qedh.Rules.CR102Players
import Qedh.Proposal
import Qedh.Rules.CR603Events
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

def State.nextTriggerController? (s : State α) : Option Player :=
  duelSeating.nextChooser? s.active (s.waiting.map AbilityInstance.controller)

/-- Each candidate is considered on the stack with its own captured modes.
An explicitly permitted choice of zero modes removes a modal trigger. -/
def AbilityProgram.triggerSelections : AbilityProgram → List (Option (List Nat) × AbilityProgram)
  | .fixed b => [(none,.fixed b)]
  | .awaitingModes m => m.selections.map fun xs => (some xs,.chosenModes m xs)
  | .chosenModes .. => []

def State.triggerHasTargets (s : State α) (a : AbilityInstance α) (program : AbilityProgram) : Bool :=
  (program.bodies?).any fun bodies =>
    let stacked := s.pushAbility {a with program} []
    (divisionBudgets? stacked (.ability ⟨{a with program}, [], 0⟩) bodies).any (fun ds =>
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
  if let some program := a.program.announce? choice.modes then
    if choice.modes == some [] then
      guard (choice.targets.isEmpty && choice.targetCounts.isEmpty && choice.divisions.isEmpty)
      return s.endDurations (.ability a.id)
    let bodies ← program.bodies?
    let proposed := s.pushAbility {a with program} choice.targets
    if let some counts := (TargetSchema.ofBodies bodies).checkedCounts? proposed.targetContext (.ability a.id) choice.targets choice.targetCounts then
      let ability := {a with program, targetCounts := counts, divisions := choice.divisions}
      let stacked := s.pushAbility ability choice.targets
      guard (divisionsFit stacked (.ability ⟨ability, choice.targets, 0⟩) bodies counts choice.divisions)
      if choice.modes.isNone || stacked.durationWatches.isEmpty then return stacked
      let retained := bodies.flatMap fun body => body.instructions.flatMap Instruction.durationConditions
      let watches := stacked.durationWatches.filter fun w => w.item != .ability a.id || retained.contains w.condition
      return {stacked with durationWatches := watches}
  guard (choice.targets.isEmpty && choice.targetCounts.isEmpty && choice.divisions.isEmpty && choice.modes.isNone && s.canOmitTrigger a)
  return s.endDurations (.ability a.id)

/-- CR 117.5, 603.3b–d. The controller orders waiting triggers bottom first.
Earlier placements can supply targets for a later mode in that same batch. -/
def stackTriggers? [DecidableEq α] (s : State α) (p : Player) (choices : List TriggerChoice) (book : Rulebook α := .empty) : Option (State α) := do
  guard (s.outcome.isNone && s.step != .untap && s.window.checksState && (pending s book).isEmpty && !s.waiting.isEmpty)
  guard (s.nextTriggerController? == some p)
  let (mine, others) := s.waiting.partition (·.controller == p)
  guard (decide ((choices.map TriggerChoice.id).Perm (mine.map AbilityInstance.id)))
  choices.foldlM (init := { s with waiting := others, deathtouchDamage := [] }) fun st choice => do
    let a ← mine.find? (·.id == choice.id)
    st.putTrigger? a choice

end Qedh
