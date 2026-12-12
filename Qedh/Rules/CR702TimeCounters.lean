import Qedh.Abilities

namespace Qedh

private def upkeep : Trigger := .begins .controller (.step .upkeep)

private def onBattlefield (text : AbilityText) : Ability α :=
  .text (.scoped (.only [.battlefield]) text)

private def entersWithCounters (kind : CounterKind) (n : Nat) : Ability α :=
  onBattlefield (.staticRules {entersWith := [⟨kind, .fixed n, .controller⟩]})

/-- CR 702.24. Read the shared age inventory after this occurrence's
placement has been processed, including any replacement of that placement. -/
def Ability.cumulativeUpkeep (cost : ResolutionCost []) : Ability α :=
  let age := NumberExpr.objectQuantity .source (.counters .age)
  onBattlefield (.triggered upkeep {instructions := [
    .putCounters (.one .source) .age 1,
    .unlessPays .controller (.repeated cost age) (.sacrifice (.one .source))]}
    (some (.matches .source (.inZone .battlefield))))

/-- CR 702.30. Echo tracks the beginning of an actual upkeep, including
additional upkeeps, and a permanent's acquisitions under each controller. -/
def Ability.echo (cost : ResolutionCost []) : Ability α :=
  onBattlefield (.triggered upkeep
    {instructions := [.unlessPays .controller cost (.sacrifice (.one .source))]}
    (some (.cameUnderControlSincePreviousUpkeep .source)))

/-- CR 702.32a, 118.12. The sacrifice is the fallback for a failed counter
payment during upkeep. Removing the last fade counter pays this upkeep. -/
def Ability.fading (n : Nat) : List (Ability α) :=
  [entersWithCounters .fade n,
    onBattlefield (.triggered upkeep {instructions := [
      .ifPaysCost .controller .mandatory (.removeCounters .source .fade 1)
        .nothing (.sacrifice (.one .source))]})]

private def removeTime : AbilityBody :=
  {instructions := [.removeCounters .source (.kind .time (some 1))]}

private def lastTimeRemoved : Trigger := .counters .thisObject (some .time) .lastRemoved

/-- CR 702.63. With no numeral, vanishing only supplies the two triggers.
Each declaration contributes its own upkeep and last-removal occurrences. -/
def Ability.vanishing (n : Option Nat := none) : List (Ability α) :=
  n.toList.map (entersWithCounters .time) ++
    [onBattlefield (.triggered upkeep removeTime (some (.matches .source (.hasCounter .time)))),
     onBattlefield (.triggered lastTimeRemoved {instructions := [.sacrifice (.one .source)]})]

def AbilityText.hasSuspend : AbilityText → Bool
  | .specialAction (.suspend ..) => true
  | .scoped _ text => text.hasSuspend
  | _ => false

/-- CR 702.62a. Both triggered abilities of a suspend declaration function
in exile. The hand portion is interpreted as its own special action. -/
def AbilityText.suspendTriggers : List AbilityText :=
  [.triggered upkeep removeTime (some (.isSuspended .source)),
   .triggered lastTimeRemoved {instructions := [
     .offerCardPlay .controller .source .play .withoutManaCost (some .exile)
       (.grantKeywordWhileControlled (.hasType .creature) .haste)]}
     (some (.matches .source (.inZone .exile)))]

end Qedh
