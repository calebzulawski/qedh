import QedhTests.XMage.Snapshot

namespace Qedh.Tests.ConditionalDurations
open Cards

/-- An ended interval blocks the effect even if the board currently satisfies
its condition. The same condition on another stack object has its own history. -/
theorem refused_after_interruption (s : State α) (origin : StackObject α) (c : DurationCondition)
    (w : DurationWatch) (mem : w ∈ s.durationWatches) (item : w.item = origin.id)
    (test : w.condition = c) (interrupted : w.ended = true) :
    (Duration.asLongAs c).canBegin s origin = false := by
  have seen : s.durationWatches.any (fun e => e.item == origin.id && e.condition == c && e.ended) = true :=
    List.any_eq_true.mpr ⟨w,mem,by simp [item,test,interrupted]⟩
  simp [Duration.canBegin,seen]

theorem new_interval_during_resolution (w : DurationWatch) (here : w.resolving = true)
    (wasFalse : w.held = false) : (w.observe true).ended = false := by
  simp [DurationWatch.observe,here,wasFalse]

private def r (n : Nat) (g := 0) : Ref := ⟨n,g⟩
private def card (f : Face Text) (p : Player) (place : Place) : Card Text := {printed := f, owner := p, place}
private def duration := Duration.asLongAs (.source (.inZone .battlefield) (some .controller))
private def controller (s : State Text) (ref : Ref) := (s.board.lookup ref).bind (·.values.controller)
private def resolve (s : State Text) := replay book s [.act .one .pass,.act .two .pass]
private def start (f : Face Text) : Option (State Text) := do
  let shield ← XMage.catalog.find? (·.name == "Accorder's Shield")
  let st : State Text := {cards := [card f .one .hand,card shield .two (.battlefield .two)]}
  let entered := enterBattlefield book st (r 0) .one
  let [trigger] := entered.waiting | none
  play? book entered (.stackTriggers .one [.plain trigger.id [.object (r 1)]])
private def steal (s : State Text) (ref : Ref) : State Text :=
  s.observeTransition {s with effects := s.effects ++ [{
    layer := .control, change := .setController .two, selector := .ref ref, timestamp := s.nextEffectTimestamp}]}
private def removeTheft (s : State Text) : State Text :=
  s.observeTransition {s with effects := s.effects.filter (·.change != .setController .two)}

private def thiefOnStack : Option (State Text) := do
  start (← XMage.catalog.find? (·.name == "Master Thief"))

/-- CR 611.2b, Master Thief. Losing and regaining the source before
resolution still breaks the original interval. Waiting and stacked triggers
carry the same watch; normal resolution retires that history. -/
theorem master_thief_before_resolution : (do
    let st ← thiefOnStack
    let lost := steal st (r 0 1)
    let regained := removeTheft lost
    let never ← resolve lost
    let later ← resolve regained
    return st.durationWatches.length == 1 && regained.durationWatches.any (·.ended) &&
      controller regained (r 0 1) == some .one && controller never (r 1) == some .two &&
      controller later (r 1) == some .two && later.effects.isEmpty && later.durationWatches.isEmpty) =
    some true := by decide

/-- Once created, every part ends on the first interruption. Neither regaining
the source nor returning the same physical card creates another control effect. -/
theorem master_thief_after_resolution : (do
    let st ← thiefOnStack
    let taken ← resolve st
    let lost := steal taken (r 0 1)
    let regained := removeTheft lost
    let absent := taken.observeTransition (taken.moveToTop (r 0 1) .exile)
    let back := enterBattlefield book absent (r 0 2) .one
    return controller taken (r 1) == some .one && taken.durationWatches.isEmpty &&
      controller lost (r 1) == some .two && controller regained (r 1) == some .two &&
      controller back (r 1) == some .two && back.effects.isEmpty && back.waiting.length == 1) =
    some true := by decide

set_option maxRecDepth 3500 in
set_option maxHeartbeats 800000 in
/-- The exception in CR 611.2b. An earlier instruction in the same resolving
ability regains control of its source and starts a new qualifying interval. -/
theorem condition_begins_during_resolution : (do
    let body := AbilityBody.withTarget (.permanent (.hasType .artifact)) fun t =>
      [.untilEndOfTurn .source .gainControl, .continuousEffect (.target t) .gainControl [] duration]
    let st ← start {grizzlyBears with abilities := [.text (.triggered .selfEnters body)]}
    let lost := steal st (r 0 1)
    let taken ← resolve lost
    let clean := finishCleanup taken book
    return controller taken (r 0 1) == some .one && controller taken (r 1) == some .one &&
      controller clean (r 0 1) == some .two && controller clean (r 1) == some .two &&
      clean.effects.all (·.duration == .indefinite)) = some true := by decide +kernel

private def ability (source : Ref) (id : Nat) : StackObject Text :=
  .ability ⟨{id,source,index := 0,key := none,controller := .one,origin := .activation {},program := .fixed {}},[],0,[]⟩
private def control (source target : Ref) (time : Nat) : Effect Text :=
  {layer := .control,timestamp := time,selector := .ref target,change := .setController .one,
   duration, resolvedFrom := some (ability source time)}

/-- Losing the first source returns the second. That ends its control of
the third object and its damage rule on the next simultaneous expiry check. -/
theorem cascade :
    let c := fun p => card grizzlyBears p (.battlefield p)
    let prevent : ActiveDamageRule := {origin := r 1, controller := .one, rule := ⟨.prevent,{}⟩, duration}
    let s : State Text := {
      cards := [c .one,c .two,c .two], effects := [control (r 0) (r 1) 1, control (r 1) (r 2) 2], damageRules := [prevent]}
    let expired := s.observeTransition (s.moveToTop (r 0) .graveyard)
    controller s (r 2) = some .one ∧ expired.effects = [] ∧ expired.damageRules = [] ∧
      controller expired (r 2) = some .two := by decide

/-- A gain-of-control instruction cannot establish its own prerequisite.
Both the characteristic and damage instructions refuse to create an effect. -/
theorem condition_never_starts :
    let st : State Text := {cards := [card grizzlyBears .two (.battlefield .two)]}
    let origin := ability (r 0) 10
    let control : Instruction [] := .continuousEffect .source .gainControl [] duration
    let prevent : Instruction [] := .createDamageRule ⟨.prevent,{}⟩ duration
    control.apply book st origin ⟨[],rfl⟩ = st ∧ prevent.apply book st origin ⟨[],rfl⟩ = st := by decide

private def saved : Except String Bool := do
  let some pending := thiefOnStack | return false
  let broken := removeTheft (steal pending (r 0 1))
  let loaded ← XMage.roundTripState broken
  let some done := resolve loaded | return false
  return loaded == broken && controller done (r 1) == some .two
#guard saved.toOption == some true

end Qedh.Tests.ConditionalDurations
