import Qedh.Rules.CR603Events

namespace Qedh

/-- CR 702.100a,c–d. Each declaration contributes an intervening-if trigger.
The power and toughness comparisons require both objects to have creature stats. -/
def Ability.evolve : Ability α :=
  let larger := fun axis => RuleCondition.greaterStat .eventSubject .source axis
  let condition := RuleCondition.neg (.both (.neg (larger .power)) (.neg (larger .toughness)))
  let body : AbilityBody := {instructions :=
    [.withCountersPlaced .source .plusOne (.constant 1) (.finishEvolve .boundObjects)]}
  .text (.triggered (.entersControlled .controller (.hasType .creature)) body (some condition))

/-- CR 702.100b. Emit the event only for the actual recipient of the placement. -/
def finishEvolve [DecidableEq α] (book : Rulebook α) (s : State α) (recipients : List Ref) : State α :=
  match recipients with
  | [r] => recordEvent book s (.evolved r)
  | _ => s

end Qedh
