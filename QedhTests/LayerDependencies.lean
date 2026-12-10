import QedhTests.XMage.Snapshot

namespace Qedh.Tests.LayerDependencies
open Cards

private def r (i : Nat) : Ref := ⟨i,0⟩
private def permanent (f : Face Text) (timestamp := 0) : Card Text :=
  {printed := f, place := .battlefield .one, owner := .one, objectTimestamp := timestamp}

private def effect (time : Nat) (needs adds : CardType) : Effect Text :=
  {layer := .typeLine, selector := .hasType needs, change := .typeLine [.addTypes [adds]], timestamp := time}

private def types (s : State Text) := (s.board.lookup (r 0)).map (·.values.face.types)

/-- The artifact effect waits for creature → artifact even though the other
effect has a later timestamp. The enchantment effect acquires a new dependency
only after the first application has changed the board. -/
theorem changing_dependencies :
    let base : State Text := {cards := [permanent grizzlyBears]}
    let a := effect 0 .creature .artifact
    let b := effect 2 .artifact .land
    let c := effect 1 .land .enchantment
    b.dependsOn base.board a ∧ !c.dependsOn base.board b ∧ c.dependsOn (a.apply base.board) b ∧
    types {base with effects := [b,{a with timestamp := 3}]} = some [.creature,.artifact,.land] ∧
    types {base with effects := [c,b,a]} = some [.creature,.artifact,.land,.enchantment] := by decide

/-- The target stays fixed. Acquiring the land type changes what a later
subtype grant can do to it. -/
theorem same_recipient_different_operation :
    let state : State Text := {cards := [permanent grizzlyBears]}
    let grant : Effect Text := {layer := .typeLine, selector := .ref (r 0), timestamp := 1,
                                change := .typeLine [.addSubtypes [.forest]]}
    let land := effect 9 .creature .land
    grant.dependsOn state.board land ∧
    (({state with effects := [grant,land]} : State Text).board.lookup (r 0)).any
      (fun o => o.values.face.subtypes.contains .forest) := by decide

/-- An outsider with an earlier timestamp still waits on a cycle. A member
waiting on a third, independent effect cannot ignore that dependency. -/
theorem cycle_boundaries :
    LayerOrder.nextIndex [[1],[2],[1]] = 1 ∧
    LayerOrder.nextIndex [[1,2],[0,2],[]] = 2 ∧ LayerOrder.nextIndex [[1,2],[0],[]] = 2 ∧
    LayerOrder.nextIndex [[1],[0],[]] = 0 ∧
    LayerOrder.nextIndex [[1],[2],[3],[]] = 3 := by decide

private def urborg : Face Text :=
  {name := "Urborg, Tomb of Yawgmoth", types := [.land], supertypes := [.legendary], abilities := [.continuous XMage.urborgRule]}
private def magus : Face Text :=
  {Decks.creature "Magus of the Moon" .red 2 1 2 2 ["Human","Wizard"] with abilities := [.continuous XMage.moonRule]}

private def moonBoard (landTime moonTime : Nat) : State Text :=
  {cards := [permanent urborg landTime, permanent magus moonTime, permanent forest]}

private def landTypes (s : State Text) := (s.board.filter (·.values.face.types.contains .land)).map (·.values.face.subtypes)

/-- Wizards' Time Spiral Remastered ruling for Urborg and Magus of the Moon.
Removing the source ability in layer four suppresses its effect even when it
would have been first by timestamp. Removing Magus restores the Swamps. -/
theorem moon_removes_urborg :
    let first := moonBoard 1 2
    let second := moonBoard 2 1
    landTypes first = [[.mountain],[.forest]] ∧ landTypes second = landTypes first ∧
    landTypes (first.moveToTop (r 1) .graveyard) = [[.swamp],[.forest,.swamp]] := by decide

/-- CR 613.9, first example. Fixed instructions to grant and remove flying
are independent. Applying either one to an object that already has the
requested characteristic leaves the other instruction the same. -/
theorem flying_by_timestamp :
    let s : State Text := {cards := [permanent grizzlyBears]}
    let grant : Effect Text := {layer := .ability, timestamp := 1, change := .grantKeyword .flying}
    let lose : Effect Text := {layer := .ability, timestamp := 2, change := .loseKeyword .flying}
    let flies := fun (es : List (Effect Text)) => (({s with effects := es} : State Text).board.lookup (r 0)).any (fun o => o.values.face.keywords.contains .flying)
    !grant.dependsOn s.board lose ∧ !lose.dependsOn s.board grant ∧ !flies [lose,grant] ∧
      flies [lose,{grant with timestamp := 3}] := by decide

/-- The first printed example in CR 613.5. Honor of the Pure applies only
while the originally black creature is white and its controller is eligible. -/
theorem honor_of_the_pure :
    let anthem : Face Text := {
      name := "Honor of the Pure", types := [.enchantment], colors := [.white],
      abilities := [.continuous {selector := .both (.hasType .creature) (.hasColor .white), change := .stats ⟨1,1⟩, controllers := .controller}]}
    let bear : Face Text := {name := "Black creature", colors := [.black], types := [.creature], stats := some ⟨2,2⟩}
    let base : State Text := {cards := [permanent bear,permanent anthem]}
    let color := fun t c => ({layer := .color,selector := .ref (r 0),timestamp := t,change := .setColors [c]} : Effect Text)
    let pt := fun (es : List (Effect Text)) => (({base with effects := es} : State Text).board.lookup (r 0)).bind Object.creatureStats
    pt [] = some ⟨2,2⟩ ∧ pt [color 1 .white] = some ⟨3,3⟩ ∧ pt [color 1 .white,color 2 .red] = some ⟨2,2⟩ := by decide

theorem counter_changes_applicability :
    let bear := {permanent grizzlyBears with counters := [.plusOne], counterStamps := [(.plusOne,9)]}
    let bonus : Effect Text := {
      layer := .ptModify, timestamp := 1, selector := .neg (.statAtMost .power .current 2),
      change := .addStats ⟨2,0⟩}
    let s : State Text := {cards := [bear], effects := [bonus]}
    ((s.board.lookup (r 0)).bind (·.creatureStats)) = some ⟨5,3⟩ := by decide

theorem definition_reads_operand :
    let small := ObjectFilter.both (.ref (r 1)) (.statAtMost .power .current 2)
    let count : StatDefinition := {power := some (.count .battlefield .all small)}
    let constant : StatDefinition := {power := some (.constant 3)}
    let dynamic := {grizzlyBears with abilities := [.defineStats count]}
    let fixed := {grizzlyBears with abilities := [.defineStats constant]}
    let s : State Text := {cards := [permanent dynamic,permanent fixed]}
    let d := StatSetting.definition (α := Text) (r 0) count none
    let f := StatSetting.definition (α := Text) (r 1) constant none
    d.dependsOn s.baseBoard f ∧ !f.dependsOn s.baseBoard d ∧
      ((s.board.lookup (r 0)).bind (·.creatureStats)) = some ⟨0,2⟩ := by decide

theorem different_layers_and_cdas :
    let base : State Text := {cards := [permanent grizzlyBears]}
    let a := effect 1 .artifact .land
    let b := effect 2 .creature .artifact
    !(a.dependsOn base.board {b with layer := .text}) ∧
    !(a.dependsOn base.board {b with characteristicDefining := true}) ∧
    ({a with characteristicDefining := true}).dependsOn base.board {b with characteristicDefining := true} := by decide

private def animate : ContinuousRule := {
  selector := .both (.hasType .artifact) (.neg (.hasType .creature))
  change := .setStats ⟨2,2⟩, additional := [.typeLine [.addTypes [.creature]]]}
private def artifact : Face Text := {name := "Artifact", types := [.artifact]}
private def source (rule : ContinuousRule) : Face Text := {
  name := "Source", types := [.enchantment], abilities := [.continuous rule]}
private def onBoard (s : State Text) (i : Nat) := s.board.lookup (r i)
private def statsAt (s : State Text) (i : Nat) := (onBoard s i).bind Object.creatureStats

set_option maxRecDepth 3000 in
/-- The noncreature-artifact selection from the third example in CR 613.6.
The type change invalidates its own selector. The later P/T part survives
the source losing its text in layer six. Leaving play starts a fresh read. -/
theorem shared_layer_recipients :
    let blank : Effect Text := {layer := .ability, selector := .ref (r 1), change := .setAbilities [], timestamp := 5}
    let s : State Text := {
      cards := [permanent artifact, permanent (source animate), permanent grizzlyBears], effects := [blank]}
    statsAt s 0 = some ⟨2,2⟩ ∧ ((onBoard s 1).map (·.values.face.abilities)) = some [] ∧
    statsAt s 2 = some ⟨2,2⟩ ∧ statsAt (s.moveToTop (r 1) .graveyard) 0 = none := by decide

set_option maxRecDepth 3000 in
/-- A later-timestamp type grant creates a dependency at the first layer.
A color change after the first layer can neither admit nor remove a recipient. -/
theorem capture_at_application :
    let rule := {animate with selector := .both (.hasType .artifact) (.hasColor .green)}
    let red : Face Text := {name := "Red creature", types := [.creature], colorIndicator := [.red], stats := some ⟨2,2⟩}
    let green := {grizzlyBears with colors := [.green]}
    let artifacts : Effect Text := {
      layer := .typeLine, timestamp := 8, selector := .hasType .creature, change := .typeLine [.addTypes [.artifact]]}
    let color := fun i c => ({layer := .color, timestamp := 9, selector := .ref (r i), change := .setColors [c]} : Effect Text)
    let double := {rule with change := .stats ⟨1,1⟩}
    let s : State Text := {
      cards := [permanent green,permanent red,permanent (source double)], effects := [artifacts,color 0 .red,color 1 .green]}
    statsAt s 0 = some ⟨3,3⟩ ∧ statsAt s 1 = some ⟨2,2⟩ ∧
    statsAt {s with cards := [permanent red,permanent red,permanent (source double)]} 1 = some ⟨2,2⟩ := by decide

set_option maxRecDepth 3000 in
/-- Dropping the ability before the first part prevents the effect from
starting. Once started, duplicate instances each contribute a later bonus. -/
theorem start_requires_source :
    let rule : ContinuousRule := {
      selector := .hasType .creature, change := .setColors [.white], additional := [.stats ⟨1,1⟩]}
    let f := {source rule with types := [.land], abilities := [.continuous rule,.continuous rule]}
    let state : State Text := {cards := [permanent grizzlyBears,permanent f]}
    let blank : Effect Text := {layer := .ability, timestamp := 2, selector := .ref (r 1), change := .setAbilities []}
    statsAt {state with cards := state.cards ++ [permanent magus]} 0 = some ⟨2,2⟩ ∧
    statsAt {state with effects := [blank]} 0 = some ⟨4,4⟩ := by decide

/-- A grant in layer six supplies a new two-sublayer ability. Two changes
within 7b keep their written order and the same recipients after the first
change invalidates the selector. -/
theorem granted_parts :
    let rule : ContinuousRule := {
      selector := .both (.hasType .creature) (.statAtMost .power .current 2)
      change := .setStat .power 3, additional := [.setStat .toughness 4,.switchStats]}
    let grant : Effect Text := {
      layer := .ability, timestamp := 2, selector := .ref (r 0), change := .grantAbilities [.continuous rule]}
    let s : State Text := {cards := [permanent grizzlyBears], effects := [grant]}
    ((onBoard s 0).bind Object.basePT) = some ⟨3,4⟩ ∧ statsAt s 0 = some ⟨4,3⟩ := by decide

#guard (XMage.roundTripState ({cards := [permanent (source animate)]} : State Text)).toOption ==
    some ({cards := [permanent (source animate)]} : State Text)

#guard (XMage.roundTripState (moonBoard 2 3)).toOption == some (moonBoard 2 3)

/-- Snapshots predating source timestamps and static effect origins remain readable. -/
private def legacySnapshot : Except String Bool := do
  let withoutField := fun (j : Lean.Json) (field : String) => do
    return Lean.Json.mkObj ((← j.getObj?).toList.filter (·.1 != field))
  let c := permanent grizzlyBears
  let e := effect 2 .creature .land
  let old : Card Text ← Lean.fromJson? (← withoutField (Lean.toJson c) "objectTimestamp")
  let oldEffect : Effect Text ← Lean.fromJson? (← withoutField (Lean.toJson e) "staticSource")
  let oldRule : ContinuousRule ← Lean.fromJson? (← withoutField (Lean.toJson XMage.urborgRule) "additional")
  return old == c && oldEffect == e && oldRule == XMage.urborgRule
#guard legacySnapshot.toOption == some true

end Qedh.Tests.LayerDependencies
