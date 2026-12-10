import QedhTests.XMage.Snapshot

namespace Qedh.Tests.Multiplication
open Cards

/-- CR 701.10d. The life change is the old signed total. All restrictions,
replacements and triggers are those of the ordinary gain or loss. -/
theorem double_life [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (env : TargetBindings slots) (who : SinglePlayer slots) (found : who.resolve s origin env = some p) :
    (Instruction.doubleLife who).apply book s origin env none = changeLifeOn book s.board s origin.sourceRef p (s.life p) := by
  simp [Instruction.doubleLife, Instruction.apply, PlayerSelection.players, NumberExpr.eval, found,
    adjustLife, LifeAdjustment.delta, Int.two_mul]

/-- CR 701.10f. Mana of the selected type is added to the existing pool.
The controller and the recipient can be different players. -/
theorem double_mana [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (env : TargetBindings slots) (who : SinglePlayer slots) (unit : Mana) (found : who.resolve s origin env = some p) :
    (Instruction.doubleMana who unit).apply book s origin env none =
      {s with mana := s.mana.set p (List.replicate ((s.mana p).count unit) unit ++ s.mana p)} := by
  simp [Instruction.doubleMana, Instruction.apply, PlayerSelection.players, NumberExpr.eval, found]

theorem doubling_requests_old_count (s : State α) (actor : Player) (holder : CounterHolder) (kind : CounterKind)
    (cs : List CounterKind) (has : s.countersAt? holder = some cs) :
    s.doubleCounterRequests actor [holder] kind =
      if cs.count kind > 0 then [⟨holder,kind,cs.count kind,some actor,true⟩] else [] := by
  simp only [State.doubleCounterRequests, show [holder].eraseDups = [holder] from rfl, List.filterMap_cons, has]
  by_cases present : kind ∈ cs <;> simp [List.count_pos_iff, present, guard, failure]

private def r (n : Nat) : Ref := ⟨n,0⟩
private def creature (pt : Stats) (owner : Player := .one) : Card Text :=
  {printed := {grizzlyBears with stats := some pt}, place := .battlefield owner, owner}
private def spell (ops : List (Instruction [])) : Card Text :=
  {printed := {name := "Spell", types := [.instant], abilities := [.text (.spell {instructions := ops})]},
   place := .stack .one, owner := .one}
private def resolve (s : State Text) := replay book s [.act .one .pass,.act .two .pass]
private def statsOf (s : State Text) (slot : Nat) := (s.board.lookup (r slot)).bind Object.creatureStats

/-- The ordinary resolution path snapshots both creatures on one board.
Changing a base characteristic afterward leaves the signed bonus intact. -/
theorem signed_group_bonuses : (do
    let st : State Text := {cards := [spell [.multiplyStats (.permanents .any) [.power,.toughness] 3 .untilEndOfTurn],
      creature ⟨-2,3⟩, creature ⟨4,1⟩ .two, {printed := forest, place := .battlefield .one, owner := .one}]}
    let scaled ← resolve st
    let [a,b] := scaled.effects | none
    let changed := scaled.edit (r 1) fun c => {c with printed := {c.printed with stats := some ⟨5,1⟩}}
    return a.timestamp == b.timestamp && a.layer == .ptModify && b.layer == .ptModify &&
      a.duration == .untilEndOfTurn && a.change == .addStats ⟨-4,6⟩ && b.change == .addStats ⟨8,2⟩ &&
      statsOf scaled 1 == some ⟨-6,9⟩ && statsOf scaled 2 == some ⟨12,3⟩ &&
      statsOf changed 1 == some ⟨1,7⟩ && statsOf changed.cleanupChanges 1 == some ⟨5,1⟩) = some true := by decide +kernel

/-- CR 613.4c/d. A switched 2/5 is observed as 5/2. Doubling its power
therefore grants +5/+0, which applies before the switch on the resulting board. -/
theorem double_power_with_switch : (do
    let subjects := ObjectSelection.controlled (.hasType .creature)
    let s : State Text := {cards := [spell [.untilEndOfTurn subjects .switchStats,
      .multiplyStats subjects [.power] 2 .untilEndOfTurn], creature ⟨2,5⟩]}
    let done ← resolve s
    return statsOf done 1) = some (some ⟨5,7⟩) := by decide +kernel

/-- The follow-up sees only creatures that actually received a counter.
The limit prevents the first placement and the old counter stays in place.
Poison on players is doubled independently of other kinds of counters. -/
theorem counters_actually_placed : (do
    let ability := Instruction.withCountersPlaced (.permanents (.hasType .creature)) .plusOne (.constant 1)
      (.sequence (.doubleCounters (.permanents (.bound .boundObjects)) .plusOne)
        (.putCounters (.bound .boundObjects) (.named "mark") 1))
    let limited := creature ⟨2,2⟩
    let s : State Text := {cards := [spell [ability,.doubleCounters (.players .eachPlayer) .poison],
      {limited with printed := {limited.printed with abilities := [.counterLimit .plusOne 1]}, counters := [.plusOne]},
      {creature ⟨1,1⟩ with counters := [.plusOne,.plusOne]}], playerCounters := ⟨[.poison,.ticket],[.poison,.poison]⟩}
    let done ← resolve s
    return statsOf done 1 == some ⟨3,3⟩ && statsOf done 2 == some ⟨7,7⟩ &&
      (done.countersAt? (.object (r 1))).map (·.count (.named "mark")) == some 0 &&
      (done.countersAt? (.object (r 2))).map (·.count (.named "mark")) == some 1 &&
      (done.playerCounters.one.count .poison,done.playerCounters.one.count .ticket,done.playerCounters.two.count .poison) ==
        (2,1,4)) = some true := by decide +kernel

#guard (do
  let s : State Text := {cards := [spell [
    .multiplyStats (.permanents .any) [.toughness] 2 .untilYourNextTurn,
    .doubleMana .controller .colorless, .doubleLife .controller,
    .withCountersPlaced (.permanents .any) .plusOne (.constant 1)
      (.doubleCounters (.permanents (.bound .boundObjects)) .plusOne)], creature ⟨1,3⟩]}
  let loaded ← (XMage.roundTripState s).toOption
  return loaded == s && resolve loaded == resolve s) == some true

end Qedh.Tests.Multiplication
