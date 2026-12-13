import QedhTests.XMage.Snapshot

namespace Qedh.Tests.CombatTiming
open Cards

private def untilBlocks : CombatTiming := ⟨some .everyone, some (.before .blockersDeclared)⟩
private def first (limit : CombatLimit) : CombatTiming := ⟨none,some limit⟩
private def r (n : Nat) : Ref := ⟨n,0⟩
private def passes : List Move := [.act .one .pass,.act .two .pass]

/-- CR 506.8g. With priority, a spell's printed combat condition and an
activated ability's timing restriction agree for every position and declaration. -/
theorem same_timing_with_priority (v : Situation α) (source spell : Object α)
    (proposed : ProposedSpell α) (when : CombatTiming) (priority : HasPriority v) :
    (ActionTiming.combat when).allows v = (CastCondition.combatTime when).test v source spell proposed := by
  simp [ActionTiming.allows, CastCondition.test]
  exact fun _ => priority

private def position (ops : List (Instruction [])) : State Text :=
  let change : Face Text := {
    name := "Change phases", types := [.instant], cost := some {}
    abilities := [.text (.spell {instructions := ops})]}
  let restriction := AbilityText.staticRules {prohibitions := [.cast (.both .sameObject (.neg (.combatTime untilBlocks)))]}
  let spell : Face Text := {
    name := "Before blocks", types := [.instant], cost := some {}
    abilities := [.text (.spell {}), .text (.scoped (.only [.hand]) restriction)]}
  let artifact : Face Text := {
    name := "Before blocks", types := [.artifact]
    abilities := [.text (.activated {} {} (.combat untilBlocks))]}
  {cards := [{printed := change, owner := .one, place := .hand}, {printed := spell, owner := .one, place := .hand},
    {printed := artifact, owner := .one, place := .battlefield .one},
    {printed := grizzlyBears, owner := .one, place := .battlefield .one, controlledSinceTurnBegan := some .one}]}

/-- Both probes use the ordinary player-facing moves and the same timing declaration. -/
private def probes (s : State Text) : Bool × Bool :=
  ((play? book s (.act .one (.cast (r 1) []))).isSome,
   (play? book s (.act .one (.activate (r 2) 0 []))).isSome)

private def grant (s : State Text) := replay book s ([.act .one (.cast (r 0) [])] ++ passes)

private def secondCombat : Option (State Text) := do
  let pre ← grant (position [.additionalPhases .controller [.combat,.main]])
  let begin ← replay book pre passes
  let declared ← replay book begin (passes ++ [Move.act .one (.attack [])])
  let endStep ← replay book declared passes
  let main ← replay book endStep passes
  let second ← replay book main passes
  guard ([pre.step,begin.step,declared.step,endStep.step,main.step,second.step] ==
    [TurnStep.precombatMain,.beginCombat,.attackers,.endCombat,.postcombatMain,.beginCombat])
  guard (probes pre == (false,false) && probes declared == (true,true) && probes endStep == (false,false))
  guard ((first (.after .attackersDeclared)).holds declared .one &&
    (first (.before .blockersDeclared)).holds declared .one && !(first (.before .damageStep)).holds endStep .one)
  return second

set_option maxHeartbeats 1200000 in
/-- CR 506.8a–g. The first combat had an empty attack declaration and no blockers step.
The next combat reopens a combat-qualified restriction. Its empty block declaration
closes that window even though nobody blocked. -/
theorem successive_combats : (do
    let second ← secondCombat
    guard (probes second == (true,true) && second.turnPhases.firstCombat == some (.played false) &&
      !(first (.before .attackersDeclared)).holds second .one &&
      !(first (.after .blockersDeclared)).holds second .one &&
      (CombatTiming.mk (some .controller) none).holds second .one &&
      !(CombatTiming.mk (some .controller) none).holds second .two)
    let attacking ← replay book second (passes ++ [.act .one (.attack [r 3])])
    let blocked ← replay book attacking (passes ++ [.act .two (.block [])])
    return (probes attacking,probes blocked,CombatTiming.afterBlockers.holds blocked .one,
      (first (.after .blockersDeclared)).holds blocked .one)) =
      some ((true,true),(false,false),true,false) := by decide +kernel

set_option maxHeartbeats 800000 in
/-- Skipping one combat consumes one pending skip. The first-combat cutoff
stays at the end of precombat main even when a later combat actually begins. -/
theorem skipped_first_combat : (do
    let pre ← grant (position [.skipNextCombat .controller,.additionalPhases .controller [.combat,.main]])
    let before := first (.before .damageStep)
    guard (before.holds pre .one && pre.turnPhases.skipCombats .one == 1)
    let main ← replay book pre passes
    let second ← replay book main passes
    return main.step == .postcombatMain && main.turnPhases.skipCombats .one == 0 &&
      main.turnPhases.firstCombat == some .skipped && !before.holds main .one &&
      second.step == .beginCombat && !before.holds second .one && probes second == (true,true)) =
      some true := by decide +kernel

set_option maxHeartbeats 800000 in
/-- Two added mains can have the same step label. Each pass through a phase
increments its ordinal. Public advancement can stop in either one or continue
to the combat phase still ahead of them. -/
theorem main_phase_numbers : (do
    let pre ← grant (position [.additionalPhases .controller [.main,.main]])
    let two := Play.nextStep book pre
    let three := Play.nextStep book two.state
    let fight := Play.advance book three.state (.atStep ⟨three.state.turn,.beginCombat⟩)
    let nth := fun (s : State Text) n => (ActionTiming.duringMain n).allows ⟨s,s.board,.one⟩
    return two.reason == .reached && three.reason == .reached && fight.reason == .reached &&
      two.state.step == .postcombatMain && three.state.step == .postcombatMain &&
      nth pre 1 && nth two.state 2 && nth three.state 3 && !nth three.state 2 &&
      (first (.before .combat)).holds three.state .one && fight.state.step == .beginCombat) = some true := by decide +kernel

/-- The end-of-combat step is still in combat. In a combat with damage, it is
after the damage step. The following main phase is after both the step and phase. -/
theorem damage_and_end_boundaries : (do
    let pre := position []
    let attackers ← replay book pre (passes ++ passes ++ [Move.act .one (.attack [r 3])])
    let blocked ← replay book attackers (passes ++ [Move.act .two (.block [])])
    let damage ← replay book blocked passes
    let endStep ← replay book damage ([.act .one (.damage [⟨r 3,.player .two,2⟩])] ++ passes)
    let main ← replay book endStep passes
    let after := fun point => first (.after point)
    return (first (.before .endOfCombatStep)).holds damage .one && !(after .damageStep).holds damage .one &&
      (after .damageStep).holds endStep .one && !(after .combat).holds endStep .one &&
      !(after .endOfCombatStep).holds endStep .one && (after .endOfCombatStep).holds main .one &&
      (after .combat).holds main .one && (after .blockersDeclared).holds main .one) = some true := by decide +kernel

/-- An older postcombat position can establish a blockers step from a nonempty
attack declaration. With no such evidence, its history stays explicitly incomplete. -/
theorem abbreviated_history :
    let s : State Text := {cards := [], step := .postcombatMain}
    let attacked := {s with attackHistory := [⟨s.turn,.one,[⟨r 0,.player .two⟩],[]⟩]}
    let later := advanceStep {attacked with turnPhases := attacked.turnPhases.skipNext .one} book
    s.currentTurnPhases.firstCombat = some .unrecordedBlocks ∧
      later.turnPhases.firstCombat = some (.played true) ∧
      (first (.after .blockersDeclared)).holds later .one = true := by decide

#guard (do
  let s ← secondCombat
  let restored ← (XMage.roundTripState s).toOption
  return restored == s && probes restored == (true,true) &&
    replay book restored passes == replay book s passes) == some true

end Qedh.Tests.CombatTiming
