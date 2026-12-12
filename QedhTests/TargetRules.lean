import QedhTests.XMage

namespace Qedh.Tests.TargetRules
open Cards

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot,generation⟩
private def card (face : Face Text) (place : Place) (owner := Player.one) : Card Text := {printed := face, place, owner}
private def instant (body : AbilityBody) : Face Text :=
  {name := "Test spell", types := [.instant], cost := some {}, abilities := [.text (.spell body)]}
private def passes (p : Player) : List Move := [.act p .pass, .act p.opponent .pass]
private def damage (n : Nat) := AbilityBody.withTarget .anyDamageTarget fun t => [.damageTarget t n]
private def counter (filter : StackFilter) := instant (AbilityBody.withTarget (.stackObject filter) fun t => [.counterStackObject t])
private def redirect (filter : StackFilter) (mode : TargetChange) (optional := false) :=
  instant (AbilityBody.withTarget (.stackObject filter) fun t => [.changeTargets t mode optional])

theorem change_keeps_arity (mode : TargetChange) (a b : List Target)
    (h : mode.permits a b = true) : a.length = b.length := by
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1

theorem accepted_change_keeps_arity (schema : TargetSchema) (ctx next : TargetContext α) (id : StackId)
    (mode : TargetChange) (old proposed : List Target)
    (h : schema.allowsChange ctx next id mode old proposed = true) : old.length = proposed.length :=
  change_keeps_arity _ _ _ (Bool.and_eq_true_iff.mp h).1

theorem illegal_self_target (ctx : TargetContext α) (f : StackFilter) (r : Ref) (id : Nat) :
    (TargetSlot.stackObject f).accepts ctx (.spell r) (.object r) = false ∧
    (TargetSlot.stackObject f).accepts ctx (.ability id) (.ability id) = false := by
  constructor
  · apply Bool.and_eq_false_iff.mpr
    left
    change ((StackId.spell r != StackId.spell r) && _) = false
    simp
  · apply Bool.and_eq_false_iff.mpr
    left
    change ((StackId.ability id != StackId.ability id) && _) = false
    simp

theorem one_occurrence_per_member :
    let g := [TargetSlot.anyNumberOfPlayers]
    bindTargetSlots g [.player .one,.player .one] = none ∧
    bindTargetSlots (g ++ [.player]) [.player .one,.player .one] =
      some [(.anyNumberOfPlayers,[.player .one]),(.player,[.player .one])] := by decide

private def countFilter (n : Nat) := StackFilter.both (.spell .any) (.targetCount n)
private def arc := AbilityBody.withDifferentTargets .anyDamageTarget .anyDamageTarget fun a b =>
  [.damageTarget a 2,.damageTarget b 1]
private def bear := {grizzlyBears with name := "Runeclaw Bear"}
private def elves : Face Text := {
  name := "Llanowar Elves", types := [.creature], subtypes := [.named "Elf",.named "Druid"],
  colors := [.green], cost := some {exact := [.colored .green]}, stats := some ⟨1,1⟩,
  abilities := [.tapForMana (.colored .green)] }
private def arcStart : State Text := {
  cards := [
  card {instant arc with name := "Arc Trail", types := [.sorcery], cost := some {exact := [.colored .red], generic := 1}} .hand,
  card {redirect (.spell .any) .chooseNew true with name := "Redirect", cost := some {exact := [.colored .blue,.colored .blue]}} .hand .two,
  card bear (.battlefield .one), card elves (.battlefield .two) .two],
  mana := ⟨[.colored .red,.colorless],[.colored .blue,.colored .blue]⟩}
private def first := Target.object (r 2)
private def second := Target.object (r 3)
private def arcPrompt := replay book arcStart [
  .act .one (.cast (r 0) [first,second]) {spent := [.colored .red,.colorless]}, .act .one .pass,
  .act .two (.cast (r 1) [.object (r 0 1)]) {spent := [.colored .blue,.colored .blue]},
  .act .two .pass, .act .one .pass]

/-- The official worked example under CR 115.7e. Intermediate duplicates
cannot invalidate a swap. The two damage amounts stay with their occurrences. -/
theorem cr115_7e_arc_trail : (do
    guard (!(isLegal book arcStart .one (.cast (r 0) [first,first])))
    let prompt ← arcPrompt
    guard (Play.decision prompt == .changeTargets .two (.spell (r 0 1)) .chooseNew true [first,second])
    guard ((play? book prompt (.changeTargets .one (some [second,first]))).isNone)
    guard ((play? book prompt (.changeTargets .two (some [second,second]))).isNone)
    let kept ← play? book prompt (.changeTargets .two none)
    guard ((kept.stack.head?.map StackObject.targets) == some [first,second])
    let changed ← play? book prompt (.changeTargets .two (some [second,first]))
    let result ← replay book changed (passes .one)
    return ((result.board.lookup (r 2)).map (·.card.damage), (result.board.lookup (r 3)).map (·.card.damage))) =
    some (some 1,some 2) := by decide

private def watcher := instant (AbilityBody.withTargets [.player,.player] fun a b =>
  [.changeLife (.target a) 1,.changeLife (.target b) 1])
private def changePosition (mode : TargetChange) : State Text := {cards := [
  card watcher (.stack .one [.player .one,.player .two]), card (redirect (countFilter 2) mode) .hand .two], window := .priority .two}
private def reachPrompt (s : State Text) : Option (State Text) :=
  replay book s ([.act .two (.cast (r 1) [.object (r 0)])] ++ passes .two)

theorem change_quantities :
    let tryMove := fun mode ts => ((reachPrompt (changePosition mode)).bind
      (play? book · (.changeTargets .two (some ts)))).isSome
    tryMove .all [.player .two,.player .one] ∧ !tryMove .all [.player .one,.player .one] ∧
    tryMove .one [.player .one,.player .one] ∧ !tryMove .one [.player .two,.player .one] ∧
    !tryMove .one [.player .one,.player .two] ∧ tryMove .any [.player .one,.player .two] ∧
    tryMove .any [.player .two,.player .one] := by decide

private def uniqueSlot := TargetSlot.permanent (.ref (r 2))
theorem mandatory_change_with_no_alternative :
    let body := AbilityBody.withTargets [uniqueSlot,.player] fun _ who => [.changeLife (.target who) 1]
    let state := fun mode => ({cards := [card (instant body) (.stack .one [first,.player .one]),
      card (redirect (countFilter 2) mode) .hand .two, card bear (.battlefield .one)], window := .priority .two} : State Text)
    (reachPrompt (state .all)).any (fun s => s.resolutionPrompt.isNone && s.stack.map StackObject.targets == [[first,.player .one]]) ∧
    (reachPrompt (state .one)).any (fun s => s.resolutionPrompt.isSome &&
      (play? book s (.changeTargets .two none)).isNone &&
      (play? book s (.changeTargets .two (some [first,.player .two]))).isSome) := by decide

private def abilityBody := damage 1
private def pinger : Face Text := {grizzlyBears with abilities := [.text (.activated {} abilityBody)]}
private def abilityStart (response : Face Text) : State Text :=
  {cards := [card pinger (.battlefield .one), card response .hand .two]}
private def activate := Action.activate (r 0) 0 [.player .two]

theorem counter_ability_independently : (do
    let activated ← play? book (abilityStart (counter .activated)) (.act .one activate)
    let waiting ← play? book activated (.act .one .pass)
    guard (!(isLegal book waiting .two (.cast (r 1) [.object (r 0)])))
    let settled ← replay book waiting ([.act .two (.cast (r 1) [.ability 0])] ++ passes .two)
    return (settled.life, settled.stack.isEmpty, (settled.board.lookup (r 0)).map Object.zone)) =
    some (.both 20,true,some .battlefield) := by decide

theorem change_stacked_ability : (do
    let start := abilityStart (redirect .activated .one)
    let prompt ← replay book start ([.act .one activate,.act .one .pass,.act .two (.cast (r 1) [.ability 0])] ++ passes .two)
    let changed ← play? book prompt (.changeTargets .two (some [.player .one]))
    let result ← replay book changed (passes .one)
    return (changed.stack.map StackObject.sourceRef, result.life)) = some ([r 0], ⟨19,20⟩) := by decide

private def copyAbility := instant (AbilityBody.withTarget (.stackObject .activated) fun t => [.copyStackObject t true])

theorem copy_stacked_ability : (do
    let activated ← play? book (abilityStart copyAbility) (.act .one activate)
    let departed := activated.moveToTop (r 0) .graveyard
    let prompt ← replay book departed ([.act .one .pass,.act .two (.cast (r 1) [.ability 0])] ++ passes .two)
    guard (Play.decision prompt == .chooseAbilityCopyTargets .two 0 [.player .two])
    let copied ← play? book prompt (.chooseCopyTargets .two [.player .one])
    guard (copied.stack.map StackObject.id == [.ability 1,.ability 0] &&
      copied.stack.map StackObject.sourceRef == [r 0,r 0] && copied.stack.map StackObject.controller == [.two,.one])
    guard (copied.stackAbilities.all fun e => e.ability.lastKnownSource.isSome)
    let result ← replay book copied (passes .one ++ passes .one)
    return result.life) = some ⟨19,19⟩ := by decide +kernel

theorem trigger_targets_at_stacking : (do
    let trigger := Ability.text (.triggered (.casts .opponents .any)
      (AbilityBody.withTarget (.stackObject (.spell .any)) fun t => [.counterStackObject t]))
    let face := {grizzlyBears with abilities := [trigger]}
    let start : State Text := {cards := [card face (.battlefield .two) .two, card (instant {}) .hand]}
    let waiting ← play? book start (.act .one (.cast (r 1) []))
    guard (waiting.stack.map StackObject.id == [.spell (r 1 1)] && waiting.waiting.length == 1)
    guard ((play? book waiting (.stackTriggers .two [.plain 0 []])).isNone)
    guard ((play? book waiting (.stackTriggers .two [.plain 0 [.ability 0]])).isNone)
    let stacked ← play? book waiting (.stackTriggers .two [.plain 0 [.object (r 1 1)]])
    let result ← replay book stacked (passes .one)
    return result.stack.isEmpty) = some true := by decide

theorem unsatisfiable_trigger_drops :
    let body := AbilityBody.withDifferentTargets uniqueSlot uniqueSlot fun _ _ => []
    let trigger := Ability.text (.triggered (.casts .opponents .any) body)
    let start : State Text := {cards := [card {grizzlyBears with abilities := [trigger]} (.battlefield .two) .two,
      card (instant {}) .hand,card bear (.battlefield .one)]}
    (play? book start (.act .one (.cast (r 1) []))).any (fun s =>
      (play? book s (.stackTriggers .two [.plain 0 []])).any (fun t => t.waiting.isEmpty && t.stack.length == 1)) := by decide

private def query (s : State Text) (f : StackFilter) : Bool :=
  (s.targetContext.lookup (.spell (r 0))).any (fun subject => f.matches s.targetContext subject (some .two))

theorem current_target_queries :
    let spell := card (instant (damage 1)) (.stack .one [first,first])
    let position : State Text := {cards := [spell,card bear .hand,card elves (.battlefield .two) .two]}
    let elfTarget := TargetDescription.object (.subtype (.named "Elf"))
    let changed := {position with effects := [{layer := .ability,timestamp := 1,selector := .ref (r 2),change := .grantKeyword .shroud}]}
    let stale := (changed.moveToTop (r 2) .graveyard).moveToTop (r 2 1) (.battlefield .two)
    let two := changed.setStackTargets (.spell (r 0)) [first,.player .one]
    query changed (.targetCount 2) ∧ query changed (.targetingOnly elfTarget) ∧
      !(TargetSlot.anyDamageTarget.accepts changed.targetContext (.spell (r 0)) first) ∧
      query stale (.targetCount 2) ∧ !query stale (.targeting elfTarget) ∧ !query stale (.targetingOnly elfTarget) ∧
      query two (.targeting elfTarget) ∧ !query two (.targetingOnly elfTarget) := by decide

theorem hexproof_follows_spell_controller :
    let face := {elves with abilities := [.keyword .hexproof]}
    let start : State Text := {
      cards := [card (instant (damage 1)) (.stack .one [.player .two]),
      card (redirect (.spell .any) .one) .hand .two,card face (.battlefield .two) .two,card face (.battlefield .one)],
      window := .priority .two}
    (reachPrompt start).any (fun s =>
      (play? book s (.changeTargets .two (some [first]))).isNone &&
      (play? book s (.changeTargets .two (some [second]))).isSome) := by decide

theorem unchanged_illegal_targets :
    let start : State Text := {cards := [card (instant arc) (.stack .one [first,second]), card bear .hand,
      card bear (.battlefield .two) .two,card bear (.battlefield .two) .two]}
    let stale := start.moveToTop (r 2) .graveyard
    (changeStackTargets? book stale (.spell (r 0)) .chooseNew [first,.player .one]).isSome ∧
      (changeStackTargets? book stale (.spell (r 0)) .chooseNew [.player .one,first]).isNone ∧
      (changeStackTargets? book stale (.spell (r 0)) .chooseNew [second,second]).isNone := by decide

theorem damage_domain :
    let cards := [bear, {bear with types := [.planeswalker]}, {bear with types := [.battle]}, forest]
    let s : State Text := {cards := cards.map (card · (.battlefield .one)) ++ [card bear .hand]}
    let legal := TargetSlot.anyDamageTarget.accepts s.targetContext (.spell (r 8))
    [legal (.player .one),legal (.object (r 0)),legal (.object (r 1)),legal (.object (r 2)),legal (.object (r 3)),
        legal (.object (r 4)),legal (.ability 0)] = [true,true,true,true,false,false,false] := by decide

theorem text_requires_targets_with_zero_chosen : (do
    let face := instant (AbilityBody.withTarget .anyNumberOfPlayers fun members =>
      [.changeLife (.group members) 3,.changeLife .controller 1])
    let s : State Text := {cards := [card face .hand]}
    let announced ← play? book s (.act .one (.cast (r 0) []))
    let top ← announced.stack.head?
    let result ← replay book announced (passes .one)
    return (top.requiresTargets book,top.isTargeted,top.targets,result.life)) = some (true,false,[],⟨21,20⟩) := by decide

theorem optional_targets_change_only_on_instruction : (do
    let face := instant (AbilityBody.withTarget .player fun t => [.changeLife (.target t) 1,.changeLife .controller 1])
    let s : State Text := {cards := [card face .hand]}
    let announced ← play? book s (.act .one (.cast (r 0) [.player .two]))
    guard ((play? book announced (.changeTargets .one (some [.player .one]))).isNone)
    let top ← announced.stack.head?
    let result ← replay book announced (passes .one)
    return (top.targets, result.life)) = some ([.player .two],⟨21,21⟩) := by decide

theorem spell_only_cannot_counter_ability :
    let s := abilityStart (counter (.spell .any))
    (replay book s [.act .one activate,.act .one .pass]).any fun waiting =>
      !(isLegal book waiting .two (.cast (r 1) [.ability 0])) := by decide

theorem spell_targets_exclude_its_activated_text :
    let face := {instant {} with abilities := [.text (.activated {} (damage 1)),.text (.spell {})]}
    let s : State Text := {cards := [card face .hand]}
    isLegal book s .one (.cast (r 0) []) ∧ !(isLegal book s .one (.cast (r 0) [.player .two])) := by decide

theorem chosen_target_count (ctx : TargetContext α) (o : StackObject α) (p : Option Player) (n : Nat) :
    (StackFilter.targetCount n).matches ctx o p = (o.targets.length == n) := rfl

private def snapshotPreservesTargetChange : Bool := decide <| (do
    let prompt ← arcPrompt
    let saved ← (XMage.decodeState (Lean.toJson prompt)).toOption
    guard (saved == prompt)
    let changed ← play? book saved (.changeTargets .two (some [second,first]))
    return changed.stack.map StackObject.targets) = some [[second,first]]

#guard snapshotPreservesTargetChange

#guard ((Lean.fromJson? (α := AbilityBody) (Lean.Json.mkObj [
  ("targetSlots", Lean.toJson [TargetSlot.player]), ("instructions", .arr #[]),
  ("distinctSlots", Lean.toJson ([(0,1)] : List (Nat × Nat)))])).toOption).isNone

end Qedh.Tests.TargetRules
