import QedhTests.XMage.Snapshot

namespace Qedh.Tests.ContinuousEffects
open Cards

private theorem keepLayer (l : Layer) (ls : List Layer) (h : l ∈ ls) : l ∈ ls.eraseDups := by
  match ls with
  | [] => simp at h
  | x :: xs =>
    rw [List.eraseDups_cons]
    by_cases eq : l = x
    · exact List.mem_cons.mpr (.inl eq)
    · apply List.mem_cons.mpr ∘ Or.inr
      exact keepLayer l _ (List.mem_filter.mpr ⟨(List.mem_cons.mp h).resolve_left eq, by simp [eq]⟩)
termination_by ls.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- Every nonempty layer of any resolving characteristic effect reaches the
scheduler. All operations of that layer occur together in their original order. -/
theorem every_resolution_layer (origin : StackObject α) (rs : List Ref) (time : Nat) (d : Duration)
    (parts : List (Layer × Modification α)) (l : Layer) (first : Modification α)
    (rest : List (Modification α)) (affected : rs ≠ [])
    (ops : parts.filterMap (fun (k,op) => if k == l then some op else none) = first :: rest) :
    ({layer := l, timestamp := time, selector := .fixedRecipients rs, change := first,
      additional := rest, duration := d, resolvedFrom := some origin} : Effect α) ∈
      Effect.fromResolution origin rs time d parts := by
  have containsFirst : first ∈ parts.filterMap (fun (k,op) => if k == l then some op else none) := by
    rw [ops]; simp
  obtain ⟨⟨k,op⟩,member,atLayer⟩ := List.mem_filterMap.mp containsFirst
  have same : k = l := by
    by_cases eq : k = l
    · exact eq
    · simp [eq] at atLayer
  have layerPresent : l ∈ (parts.map Prod.fst).eraseDups :=
    keepLayer l _ (List.mem_map.mpr ⟨(k,op),member,same⟩)
  unfold Effect.fromResolution
  simp only [List.isEmpty_iff,affected,if_false]
  apply List.mem_filterMap.mpr
  refine ⟨l,layerPresent,?_⟩
  dsimp only
  rw [ops]
  rfl

/-- CR 613.6. A resolving effect emits every occupied layer and fixes its
recipients across those layers. A started static effect cannot acquire a new
recipient during the same board evaluation. -/
theorem layers_keep_recipients (origin : StackObject α) (rs : List Ref) (time : Nat) (d : Duration)
    (parts : List (Layer × Modification α)) (st : StartedEffect) (l : Layer) (o : Object α) :
    (∀ e ∈ Effect.fromResolution origin rs time d parts, e.selector = .fixedRecipients rs ∧
      e.timestamp = time ∧ e.duration = d ∧ e.resolvedFrom = some origin) ∧
    (∀ first rest, rs ≠ [] →
      parts.filterMap (fun (k,op) => if k == l then some op else none) = first :: rest →
      ({layer := l, timestamp := time, selector := .fixedRecipients rs, change := first,
        additional := rest, duration := d, resolvedFrom := some origin} : Effect α) ∈
        Effect.fromResolution origin rs time d parts) ∧
    (st.recipients.contains o.ref = false → st.applyTo l o = o) :=
  ⟨fun _ => Effect.fromResolution_shared origin rs time d parts,
   every_resolution_layer origin rs time d parts l,
   st.unchanged_outside l o⟩

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot,generation⟩
private def card (f : Face Text) (p : Player) (place : Place) : Card Text :=
  {printed := f, owner := p, place}
private def artifact : Face Text := {name := "Artifact", types := [.artifact]}
private def spell (instructions : List (Instruction [])) : Card Text :=
  card {name := "Spell", types := [.instant], abilities := [.text (.spell {instructions})]} .one (.stack .one [])
private def resolve (s : State Text) := replay book s [.act .one .pass,.act .two .pass]
private def pt (s : State Text) (ref : Ref) := (s.board.lookup ref).bind Object.creatureStats

/-- The third printed CR 613.6 example. Both players' noncreature artifacts
become 2/2s. The already-creature artifact retains its 4/4 stats. -/
private def artifactPosition : State Text :=
  let other := {artifact with types := [.artifact,.creature], stats := some ⟨4,4⟩}
  let select := ObjectSelection.permanents (.both (.hasType .artifact) (.neg (.hasType .creature)))
  {cards := [card artifact .one (.battlefield .one), card artifact .two (.battlefield .two),
    card other .two (.battlefield .two), card artifact .one .hand,
    spell [.untilEndOfTurn select (.typeLine [.addTypes [.creature]]) [.setStats ⟨2,2⟩]]]}

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
theorem noncreature_artifacts : (do
    let s ← resolve artifactPosition
    let late := enterBattlefield book s (r 3) .one
    let blink := enterBattlefield book (late.moveToTop (r 0) .exile) (r 0 1) .one
    let clean := finishCleanup s book
    return s.effects.map (·.selector) == [.refs [r 0,r 1],.refs [r 0,r 1]] &&
      s.effects.map (·.timestamp) == [1,1] && s.effects.all (·.resolvedFrom == artifactPosition.stack.head?) &&
      pt s (r 0) == some ⟨2,2⟩ && pt s (r 1) == some ⟨2,2⟩ && pt s (r 2) == some ⟨4,4⟩ &&
      pt late (r 3 1) == none && pt blink (r 0 2) == none && pt blink (r 1) == some ⟨2,2⟩ &&
      pt clean (r 0) == none && clean.effects.isEmpty) = some true := by decide +kernel

/-- The second printed CR 613.6 example uses the catalogue declaration. The
stolen tapped creature untaps and can act for its new controller immediately.
After cleanup its original controller gets it back and the haste grant expires. -/
theorem act_of_treason : (do
    let face ← XMage.catalog.find? (·.name == "Act of Treason")
    let victim := {card grizzlyBears .two (.battlefield .two) with tapped := true, controlledSinceTurnBegan := some .two}
    let s : State Text := {cards := [victim,card face .one (.stack .one [.object (r 0)])]}
    let st ← resolve s
    let stolen ← st.board.lookup (r 0)
    let back ← (finishCleanup st book).board.lookup (r 0)
    return stolen.values.controller == some .one && !stolen.card.tapped && stolen.card.controlledSinceTurnBegan.isNone &&
      stolen.canUseCreatureSymbols .one && back.values.controller == some .two && !back.values.face.keywords.contains .haste) = some true := by decide

/-- Two writes in one sublayer retain their order. Both apply to a single set
and model a single dependency-scheduler entry. An unstated duration persists. -/
theorem default_duration_and_same_layer : (do
    let s : State Text := {cards := [card grizzlyBears .one (.battlefield .one), spell [
      .continuousEffect (.permanents (.statAtMost .power .current 2)) (.setStat .power 3)
        [.setStat .power 4,.setStat .toughness 5]]]}
    let st ← resolve s
    let [e] := st.effects | none
    return e.layer == .ptSet && e.change == .setStat .power 3 && e.duration == .indefinite &&
      e.additional == [.setStat .power 4,.setStat .toughness 5] && pt st (r 0) == some ⟨4,5⟩ &&
      pt (finishCleanup st book) (r 0) == some ⟨4,5⟩) = some true := by decide

/-- Changing the operand of the second operation creates a dependency for
the whole effect. The later land grant must go first for Forest to apply. -/
theorem dependency_in_later_operation : (do
    let s : State Text := {cards := [card grizzlyBears .one (.battlefield .one),spell []]}
    let origin ← s.stack.head?
    let [group] := Effect.fromResolution origin [r 0] 1 .untilEndOfTurn [
      (.typeLine,.typeLine [.addTypes [.artifact]]),(.typeLine,.typeLine [.addSubtypes [.forest]])] | none
    let land : Effect Text := {
      layer := .typeLine, selector := .ref (r 0), timestamp := 2, change := .typeLine [.addTypes [.land]]}
    let after := {s with effects := [group,land]}
    let result ← after.board.lookup (r 0)
    return group.dependsOn s.baseBoard land && !land.dependsOn s.baseBoard group &&
      result.values.face.subtypes.contains .forest) = some true := by decide

/-- The two examples of CR 611.2c in a single resolution. A later white
creature misses the stat bonus, but the prevention rule applies to its damage. -/
theorem fixed_and_live_selections : (do
    let white : Face Text := {name := "White creature", types := [.creature], colorIndicator := [.white], stats := some ⟨1,1⟩}
    let select := ObjectSelection.permanents (.both (.hasType .creature) (.hasColor .white))
    let s : State Text := {cards := [card white .one (.battlefield .one), card white .two .hand,
      spell [.untilEndOfTurn select (.stats ⟨1,1⟩),
             .createDamageRule ⟨.prevent,{dealer := .matching (.hasType .creature)}⟩ .untilEndOfTurn]]}
    let st ← resolve s
    let late := enterBattlefield book st (r 1) .two
    let repaint : Effect Text := {layer := .color, change := .setColors [.red], selector := .ref (r 0), timestamp := 9}
    let red := {late with effects := late.effects ++ [repaint]}
    let damage : DamageEvent Text := ⟨r 1 1,red.board.lookup (r 1 1),.player .one,1,false⟩
    return pt red (r 0) == some ⟨2,2⟩ && pt red (r 1 1) == some ⟨1,1⟩ &&
      (dealDamage book red [damage]).life.one == 20) = some true := by decide

/-- CR 611.3c. Entry triggers see the anthem's bonus on the arriving 1/1.
Only the trigger for power greater than one sees a qualifying entrant. -/
theorem entry_reads_static_effect :
    let white : Face Text := {name := "White creature", types := [.creature], colorIndicator := [.white], stats := some ⟨1,1⟩}
    let anthem : Face Text := {name := "Anthem", types := [.enchantment], abilities := [
      .continuous {selector := .both (.hasColor .white) (.hasType .creature), change := .stats ⟨1,1⟩},
      .text (.triggered (.enters (.statAtMost .power .current 1)) {}),
      .text (.triggered (.enters (.neg (.statAtMost .power .current 1))) {instructions := [.changeLife .controller 1]})]}
    let s : State Text := {cards := [card white .one .hand,card anthem .one (.battlefield .one)]}
    let entry := enterBattlefield book s (r 0) .one
    pt entry (r 0 1) = some ⟨2,2⟩ ∧ entry.waiting.flatMap (fun a => a.program.possibleBodies.map (·.instructions.length)) = [1] := by decide

private def snapshotChecks : Except String Bool := do
  let some st := resolve artifactPosition | return false
  let some origin := artifactPosition.stack.head? | return false
  let extra := Effect.fromResolution origin [r 0,r 1] 10 .indefinite
    [(.ptSet,.setStat .power 4),(.ptSet,.setStat .toughness 5)]
  let withGroup := {st with effects := st.effects ++ extra}
  let loaded ← XMage.roundTripState withGroup
  let old := Lean.Json.mkObj [("untilEndOfTurn",Lean.Json.mkObj [
    ("objects",Lean.toJson (ObjectSelection.source (slots := []))),("change",Lean.toJson (TemporaryChange.keyword .haste))])]
  let op : Instruction [] ← Lean.fromJson? old
  let oldEffect := (← (Lean.toJson ({layer := .color, timestamp := 1, change := .setColors [.white]} : Effect Text)).getObj?).toList
  let fixed : Effect Text ← Lean.fromJson? (Lean.Json.mkObj (oldEffect.filter fun (k,_) => k != "additional" && k != "staticSource"))
  return fixed.additional.isEmpty && fixed.staticSource.isNone && loaded == withGroup && op == .untilEndOfTurn .source (.keyword .haste)
#guard snapshotChecks.toOption == some true

end Qedh.Tests.ContinuousEffects
