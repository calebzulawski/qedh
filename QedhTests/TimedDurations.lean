import QedhTests.XMage.Snapshot

namespace Qedh.Tests.TimedDurations
open Cards

private def bear : Ref := ⟨1,0⟩
private def passes : List Move := [.act .one .pass, .act .two .pass]

private def position (instructions : List (Instruction [])) (abilities : List (Ability Text) := []) : State Text :=
  let spell : Face Text := {name := "Spell", types := [.instant], abilities := [.text (.spell {instructions})]}
  {cards := [{printed := spell, place := .stack .one, owner := .one},
    {printed := {grizzlyBears with abilities}, owner := .one, place := .battlefield .one,
     controlledSinceTurnBegan := some .one}]}

private def buff (duration : Duration) (what : TemporaryChange := .stats ⟨1,0⟩) : Instruction [] :=
  .continuousEffect (.controlled (.hasType .creature)) what [] duration

private def power (s : State Text) := (s.board.lookup bear).bind (·.creatureStats) |>.map (·.power)

set_option maxHeartbeats 1000000 in
/-- CR 500.5a and 511.2. A creature's end-of-combat trigger can resolve while
its bonus still applies. A consecutive combat begins with the bonus gone.
Skipping the blockers step leaves its own duration intact. -/
theorem consecutive_combats : (do
    let endBlocks : Duration := .until ⟨.begins (.step .blockers),.everyone,.any⟩
    let watch := AbilityText.triggered (.begins .everyone (.step .endCombat)) {}
    let pre ← replay book (position [buff .untilEndOfCombat, buff endBlocks,
      .additionalPhases .controller [.combat,.combat]] [.text watch]) passes
    let begin ← replay book pre passes
    let nobody ← replay book begin (passes ++ [.act .one (.attack [])])
    let ending ← replay book nobody passes
    let [trigger] := ending.waiting | none
    let responded ← replay book ending (.stackTriggers .one [.plain trigger.id] :: passes)
    let again ← replay book responded passes
    let declared ← replay book again (passes ++ [.act .one (.attack [bear])])
    let blockers ← replay book declared passes
    return [ending.step, again.step, blockers.step] == [.endCombat,.beginCombat,.blockers] &&
      [power ending, power responded, power again, power blockers] == [some 4,some 4,some 3,some 2]) =
    some true := by decide +kernel

/-- CR 500.4. A creature regains its printed trigger in time to see the
beginning that ends an ability-removing effect. -/
theorem expiration_before_triggers : (do
    let check : Duration → Option Nat := fun deadline => do
      let watch := AbilityText.triggered (.begins .everyone (.step .endCombat)) {}
      let denied ← replay book (position [buff deadline .removeAbilities] [.text watch]) passes
      let attackers ← replay book denied (passes ++ passes ++ [.act .one (.attack [])])
      let ending ← replay book attackers passes
      return ending.waiting.length
    let regained ← check (.until ⟨.begins (.step .endCombat),.everyone,.any⟩)
    let suppressed ← check .untilEndOfCombat
    return (regained,suppressed)) = some (1,0) := by decide +kernel

set_option maxHeartbeats 800000 in
/-- CR 500.4–5 and 510.4. Determine who has first strike as the first damage
step begins, including the expiration of a grant at either adjacent boundary. -/
theorem first_strike_at_damage : (do
    let damageStep : Duration → Option (TurnStep × List Ref) := fun d => do
      let pre ← replay book (position [buff d (.keyword .firstStrike)]) passes
      let attackers ← replay book pre (passes ++ passes ++ [.act .one (.attack [bear])])
      let blockers ← replay book attackers (passes ++ [.act .two (.block [])])
      let damage ← replay book blockers passes
      return (damage.step,damage.firstStrikers)
    let atEnd ← damageStep (.until ⟨.ends (.step .blockers),.everyone,.any⟩)
    let atStart ← damageStep (.until ⟨.begins (.step .damage),.everyone,.any⟩)
    let throughCombat ← damageStep .untilEndOfCombat
    return [atEnd,atStart,throughCombat] == [(.damage,[]),(.damage,[]),(.firstDamage,[bear])]) =
    some true := by decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
/-- CR 611.2a and 514.2. Resolution binds the relative turn once. A spell in
the graveyard can still shield its controller until cleanup of their next
turn, including an extra turn taken before the opponent's. -/
theorem next_turn_cleanup : (do
    let effects := [buff .untilEndOfYourNextTurn, .createDamageRule ⟨.prevent,{}⟩ .untilEndOfYourNextTurn]
    let made ← replay book (position effects) passes
    let [effect] := made.effects | none
    let [shield] := made.damageRules | none
    guard (effect.duration == .until ⟨.cleanup,.controller,.after made.turn⟩ &&
      shield.duration == effect.duration)
    let cleanup := fun (s : State Text) => finishCleanup {s with step := .cleanup} book
    let opponent := cleanup made
    let next := cleanup opponent
    let ended := cleanup next
    let scheduled ← replay book (position (effects ++ [.extraTurns .controller 1])) passes
    let extra := cleanup scheduled
    return opponent.active == .two && next.active == .one && extra.active == .one &&
      power opponent == some 3 && power next == some 3 && power extra == some 3 &&
      ended.damageRules.isEmpty && power ended == some 2 && (cleanup extra).damageRules.isEmpty &&
      power (cleanup extra) == some 2) = some true := by decide +kernel

#guard (do
  let s ← replay book (position [buff .untilEndOfYourNextTurn,
    .delay (.begins .everyone (.step .endCombat)) (.until .yourNextTurn) [] .nothing]) passes
  let saved ← (XMage.roundTripState s).toOption
  return saved == s && (startNextTurn saved == startNextTurn s)) == some true

/-- CR 614.10a. The skip applies to the next actual candidate even when
an extra turn is added afterward. An unspent skip and a next-turn deadline
both survive until another turn of that player would begin. -/
theorem skipped_turns_and_deadlines : (do
    let skip : Instruction [] := .skipTurns .controller (.constant 1)
    let s ← replay book (position [buff .untilYourNextTurn, skip, skip, .extraTurns .controller 1]) passes
    let bob := startNextTurn s
    let bobAgain := startNextTurn bob
    let alice := startNextTurn bobAgain
    return s.active == .one && s.currentTurnRecord.skips.one == 2 &&
      [bob.active, bobAgain.active, alice.active] == [.two,.two,.one] &&
      [bob.turn,bobAgain.turn,alice.turn] == [s.turn + 1,s.turn + 2,s.turn + 3] &&
      [bob.currentTurnRecord.skips.one,bobAgain.currentTurnRecord.skips.one] == [1,0] &&
      bobAgain.currentTurnRecord.taken == ⟨1,2⟩ && alice.currentTurnRecord.taken == ⟨2,2⟩ &&
      [power bob,power bobAgain,power alice] == [some 3,some 3,some 2]) = some true := by decide +kernel

/-- A skip for either player can consume an extra turn. Only the surviving
turn is counted, and its original extra-turn designation is preserved. -/
theorem both_players_skip_queued_turns :
    let r : TurnRecord := {
      schedule := ⟨[⟨.two,true⟩,⟨.one,true⟩,⟨.two,true⟩],.two⟩
      taken := ⟨1,0⟩, skips := ⟨1,1⟩}
    r.advance = (.two, {schedule := ⟨[],.two⟩, taken := ⟨1,1⟩, extra := true}) := by decide +kernel

#guard (do
  let s ← replay book (position [.skipTurns .eachPlayer (.constant 3)]) passes
  let saved ← (XMage.roundTripState s).toOption
  return s == saved && saved.currentTurnRecord.skips == ⟨3,3⟩) == some true

#guard (do
  let r := TurnRecord.alternating .two 2
  let fields ← (Lean.toJson r).getObj?
  let old : TurnRecord ← Lean.fromJson? (.obj (fields.erase "skips"))
  return old == r).toOption == some true

end Qedh.Tests.TimedDurations
