import QedhTests.XMage

namespace Qedh.Tests.VariableTargets
open Cards Lean

/-- CR 115.3 imposes exactly per-occurrence uniqueness on a well-sized
announcement. An object can appear in any number of different occurrences. -/
theorem per_occurrence_iff (slots : List TargetSlot) (ts : List Target) (counts : List Nat)
    (groups : List (TargetSlot × List Target)) :
    bindTargetSlots slots ts counts = some groups ↔ splitTargetSlots slots ts counts = some groups ∧
      ∀ g ∈ groups, g.2.Nodup := by
  rw [bindTargetSlots, Option.filter_eq_some_iff, List.all_eq_true]
  constructor
  · rintro ⟨split, valid⟩
    exact ⟨split, fun ⟨slot, members⟩ h => of_decide_eq_true (valid (slot,members) h)⟩
  · rintro ⟨split, valid⟩
    exact ⟨split, fun ⟨slot, members⟩ h => decide_eq_true (valid (slot,members) h)⟩

private def creatures (range : TargetRange) : TargetSlot :=
  .objectGroup range (.inPrivateZone .graveyard .controller (.hasType .creature))

private def partition := AbilityBody.withTargets [creatures (.upTo 2), creatures (.upTo 2)] fun hand exile =>
  [.returnToHand (.bound hand), .exileObjects (.bound exile)]

private def start (body : AbilityBody) : State Text :=
  let face : Face Text := {name := "Witness", types := [.instant], cost := some {}, abilities := [.text (.spell body)]}
  let bear : Card Text := {printed := grizzlyBears, place := .graveyard, owner := .one}
  {cards := [{printed := face, place := .hand, owner := .one}, bear, bear, bear]}

private def pair : List Target := [.object ⟨1,0⟩, .object ⟨2,0⟩]

private def announce (s : State Text) (ts : List Target) (counts : List Nat) := do
  let move ← Play.prepareCast? book s .one ⟨0,0⟩ ts (choices := {targetCounts := counts})
  play? book s move

private def finish (s : State Text) := replay book s [.act .one .pass, .act .two .pass]

private def destinations (counts : List Nat) := do
  let s ← announce (start partition) pair counts
  let next ← finish s
  let first ← next.board.lookup ⟨1,1⟩
  let second ← next.board.lookup ⟨2,1⟩
  return (s.stack.map StackObject.targetCounts, first.zone, second.zone)

/-- The same flat list can be three different legal announcements. Resolution
uses the partition chosen by the player, even if one group is empty. -/
theorem announced_partitions :
    destinations [2,0] = some ([[2,0]], .hand .one, .hand .one) ∧
    destinations [1,1] = some ([[1,1]], .hand .one, .exile) ∧
    destinations [0,2] = some ([[0,2]], .exile, .exile) := by decide +kernel

theorem per_occurrence :
    let s := start partition
    let ok := fun ts counts => (announce s ts counts).isSome
    let repeated := [Target.object ⟨1,0⟩,.object ⟨1,0⟩]
    [ok pair [], ok pair [2], ok pair [2,0,0], ok pair [3,0], ok repeated [2,0],
      ok repeated [1,1], ok [.player .one] [1,0]] =
      [false,false,false,false,false,true,false] := by decide +kernel

private def recover (range : TargetRange) := AbilityBody.withTarget (creatures range) fun refs =>
  [.returnToHand (.bound refs), .changeLife .controller 1]

theorem inferred_and_explicit_agree :
    announce (start (recover (.upTo 2))) pair [] = announce (start (recover (.upTo 2))) pair [2] := by
  decide +kernel

theorem group_availability :
    let ctx := {(start partition).targetContext with proposedController := some .one}
    let possible := fun (ranges : List TargetRange) distinct =>
      (TargetSchema.mk (ranges.map creatures) distinct).hasAssignment ctx (.spell ⟨0,1⟩)
    [possible [.exactly 2, .exactly 2] [], possible [.exactly 2, .exactly 2] [(0,1)],
      possible [.upTo 0, .exactly 3] [(0,1)], possible [⟨3,some 2⟩] []] = [true,false,true,false] := by
  decide +kernel

private def recheck (range : TargetRange) (ts : List Target) (lost : List Ref) := do
  let s ← announce (start (recover range)) ts []
  let changed := lost.foldl (fun (st : State Text) r => st.moveToTop r .exile) s
  let result ← finish changed
  return (s.stack.map StackObject.targetCounts, result.life .one, (result.board.inZone (.hand .one)).length)

/-- CR 608.2b checks the surviving members, even when fewer survive than
the announcement minimum. Choosing zero differs from losing every target. -/
theorem surviving_targets :
    recheck (.exactly 2) pair [⟨1,0⟩] = some ([[2]],21,1) ∧
    recheck (.exactly 2) pair [⟨1,0⟩,⟨2,0⟩] = some ([[2]],20,0) ∧
    recheck (.upTo 2) [] [] = some ([[0]],21,0) := by decide +kernel

theorem copy_and_retarget : (do
    let s ← announce (start partition) pair [1,1]
    let id := StackId.spell ⟨0,1⟩
    let replacement := [Target.object ⟨2,0⟩, .object ⟨3,0⟩]
    let changed ← changeStackTargets? book s id .all replacement
    guard ((changeStackTargets? book s id .chooseNew [.object ⟨1,0⟩]).isNone)
    let copied ← copyStackObject? book changed id .one (some pair)
    return copied.stack.map (fun o => (o.targets,o.targetCounts))) =
      some [(pair,[1,1]),([.object ⟨2,0⟩,.object ⟨3,0⟩],[1,1])] := by decide +kernel

private def activationState : State Text :=
  let s := start partition
  let active := {grizzlyBears with abilities := [.text (.activated {} partition)]}
  {s with cards := s.cards.set 0 {printed := active, owner := .one, place := .battlefield .one}}

theorem activation_and_copy : (do
    let m ← Play.prepareActivation? book activationState .one ⟨0,0⟩ 0 pair {targetCounts := [2,0]}
    let s ← play? book activationState m
    let copy ← copyStackObject? book s (.ability 0) .one
    return copy.stack.map StackObject.targetCounts) = some [[2,0],[2,0]] := by decide +kernel

theorem trigger_announcement : (do
    let s := start {}
    let trigger := {grizzlyBears with abilities := [.text (.triggered (.casts .controller .any) partition)]}
    let waiting ← announce {s with cards := s.cards ++ [{printed := trigger, owner := .one, place := .battlefield .one}]} [] []
    let stacked ← play? book waiting (.stackTriggers .one [{id := 0, targets := pair, targetCounts := [0,2]}])
    return stacked.stack.map StackObject.targetCounts) = some [[0,2],[]] := by decide +kernel

/-- CR 115.8, 700.2c/d. Each repetition binds its own variable-size
group. Both choices pause resolution before the following mode executes. -/
theorem repeated_modal_groups : (do
    let group := creatures (.upTo 2)
    let recover : SpellMode := {body := AbilityBody.withTarget group fun refs =>
      [.chooseBetween .controller (.returnToHand (.bound refs)) .nothing]}
    let exile : SpellMode := {body := AbilityBody.withTarget group fun refs => [.exileObjects (.bound refs)]}
    let land : SpellMode := {body := AbilityBody.withTarget (.permanent (.hasType .land)) fun _ => []}
    let modes : ModalAbility := {
      first := recover, second := exile, further := [land], allowRepeats := true, limit := .count 1 3}
    let s := (start {}).edit ⟨0,0⟩ fun c => {c with printed.abilities := [.text (.modalSpell modes)]}
    let targets := pair ++ [.object ⟨3,0⟩]
    let move ← Play.prepareCast? book s .one ⟨0,0⟩ targets (choices := {targetCounts := [0,1,2]})
      (modes := [[1,0,0]])
    let stacked ← play? book s move
    let replacement := [Target.object ⟨2,0⟩, .object ⟨1,0⟩, .object ⟨3,0⟩]
    let changed ← changeStackTargets? book stacked (.spell ⟨0,1⟩) .any replacement
    guard ((changed.cards[0]?).any fun c => c.chosenModes == [[0,0,1]] && c.targetCounts == [0,1,2])
    let first ← finish changed
    guard (Play.decision first book == .confirm .one [true,false])
    let second ← play? book first (.confirm .one true)
    guard (Play.decision second book == .confirm .one [true,false] &&
      (second.board.inZone (.graveyard .one)).length == 3)
    let done ← play? book second (.confirm .one true)
    return ((← done.cards[1]?).place, (← done.cards[2]?).place, (← done.cards[3]?).place,
      done.stack.isEmpty)) = some (.exile,.hand,.exile,true) := by decide +kernel

#guard (do
  let s ← announce (start partition) pair [1,1]
  return (← (XMage.roundTripState s).toOption) == s) == some true
#guard (fromJson? (json% "anyNumberOfPlayers") : Except String TargetSlot).toOption == some (.playerGroup {})
#guard (fromJson? (json% {object: {condition: "any"}}) : Except String TargetSlot).toOption == some (.object .any)

end Qedh.Tests.VariableTargets
