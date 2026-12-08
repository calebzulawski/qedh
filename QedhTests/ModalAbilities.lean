import QedhTests.XMage

namespace Qedh.Tests.ModalAbilities
open Cards

private def ref (i : Nat) : Ref := ⟨i,0⟩
private def gain (n : Int) : SpellMode := {body := {instructions := [.changeLife .controller n]}}
private def hit : SpellMode := {body := AbilityBody.withTarget .player fun p => [.changeLife (.target p) (-2)]}
private def selfPower : SpellMode := {body := {instructions := [.adjustLife .controller .gain (.powerOf .source)]}}
private def options : ModalAbility where
  first := hit
  second := selfPower
  further := [gain 4]
  limit := .count 1 2
  allowRepeats := true
private def watcher (text : AbilityText) (pt := Stats.mk 3 3) : Card Text :=
  {printed := {grizzlyBears with stats := some pt,abilities := [.text text]},owner := .one,place := .battlefield .one}
private def passes := [Move.act .one .pass,.act .two .pass]
private def put (s : State Text) (m : Option (List Nat)) (ts : List Target := []) :=
  play? book s (.stackTriggers .one [.mk 0 ts m])
private def fire (m : ModalAbility) (pt := Stats.mk 3 3) : State Text :=
  recordEvent book {cards := [watcher (.modalTriggered .selfEnters m) pt]} (.enteredBattlefield (ref 0))

-- The mana and sacrifice costs belong to the activation. Both occurrences
-- select targets before payment, and the copy cannot reannounce modes.
theorem activated_modes_and_copy : (do
    let costs : ActivationCost := {mana := {generic := 1},zoneCosts := [.source .sacrifice]}
    let s : State Text := {cards := [watcher (.modalActivated costs options)],mana := ⟨[.colorless],[]⟩}
    guard ((Play.prepareActivation? book s .one (ref 0) 0 [.player .two]).isNone)
    guard ((Play.prepareActivation? book s .one (ref 0) 0 [] (modes := some [0])).isNone)
    let cast ← Play.prepareActivation? book s .one (ref 0) 0 [.player .two,.player .two] (modes := some [0,0])
    let t ← play? book s cast
    guard (t.mana .one == [] && (t.cards[0]?).any (·.place == .graveyard))
    let u ← copyStackObject? book t (.ability 0) .two (some [.player .one,.player .one])
    guard (u.stackAbilities.all fun e => e.ability.program == .chosenModes options [0,0])
    guard ((changeStackTargets? book u (.ability 1) .any []).isNone)
    let v ← replay book u (passes ++ passes)
    return (v.life .one,v.life .two)) = some (16,16) := by decide +kernel

theorem source_leaves_before_modes : (do
    let s := fire options ⟨3,0⟩
    guard (s.waiting.map (·.program) == [.awaitingModes options] && (put s (some [1])).isNone)
    let t ← play? book s (.stateBased [0])
    guard ((put t none).isNone && (put t (some [4])).isNone)
    let u ← put t (some [1,1])
    let a ← u.stackAbilities.head?
    guard (a.ability.program == .chosenModes options [1,1] && a.ability.lastKnownSource.isSome)
    let v ← replay book u passes
    return (v.life .one,v.waiting.length,v.stack.length)) = some (26,0,0) := by decide +kernel

private def needs (kind : CardType) : SpellMode where
  body := AbilityBody.withTarget (.permanent (.hasType kind)) fun target =>
    [.putCountersBy (.target target) .plusOne (.constant 1)]
private def needsPermanent : ModalAbility := {first := needs .creature,second := needs .land}

theorem no_legal_mode_after_state_based_actions : (do
    let s := fire needsPermanent ⟨3,0⟩
    let t ← play? book s (.stateBased [0])
    guard ((put t (some [0]) [.object (ref 0)]).isNone && (put t (some [])).isNone)
    let dropped ← put t none
    return (dropped.stack.length,dropped.waiting.length,dropped.priorityHolder? book)) =
    some (0,0,some .one) := by decide +kernel

theorem legal_mode_cannot_be_omitted :
    let s := fire needsPermanent
    (put s none).isNone ∧ (put s (some [1])).isNone ∧ (put s (some [0]) [.object (ref 0)]).isSome := by decide +kernel

theorem explicit_zero_removes_trigger :
    let s := fire {options with limit := .count 0 1}
    (put s none).isNone ∧ (put s (some [])).any (fun t => t.stack.isEmpty && t.waiting.isEmpty) ∧
    (put s (some []) [.player .two]).isNone ∧ (put s (some [2]) >>= (replay book · passes)).any
      (fun v => v.life .one == 24) := by decide +kernel

private def targetsAbility : SpellMode := {body := AbilityBody.withTarget (.stackObject .triggered) fun t => [.counterStackObject t]}
-- Two pending triggers controlled by the active player. The second one can
-- target the previously stacked trigger, but cannot name it in reverse order.
theorem modes_see_earlier_placements :
    let condition := Trigger.selfEnters
    let m : ModalAbility := {first := targetsAbility,second := needs .land}
    let face := {grizzlyBears with abilities := [.text (.triggered condition {}),.text (.modalTriggered condition m)]}
    let s := recordEvent book ({cards := [{printed := face,owner := .one,place := .battlefield .one}]} : State Text)
      (.enteredBattlefield (ref 0))
    let normal := TriggerChoice.plain 0 []
    let modal := TriggerChoice.mk 1 [.ability 0] (some [0])
    (play? book s (.stackTriggers .one [modal,normal])).isNone ∧
    (play? book s (.stackTriggers .one [normal,.plain 1 []])).isNone ∧
    (play? book s (.stackTriggers .one [normal,modal]) >>= (replay book · passes)).any (·.stack.isEmpty) ∧
    (play? book s (.stackTriggers .one [.plain 1 [],normal])).any (fun t => t.stack.length == 1) := by decide +kernel

-- With two real options, the affected player chooses on resolution. The
-- source's controller has already chosen the mode and cannot choose the card.
theorem specter_discard_choice : (do
    let cards : List (Card Text) := [
      {printed := blizzardSpecter, owner := .one, place := .battlefield .one},
      {printed := forest,owner := .two,place := .hand},
      {printed := grizzlyBears,owner := .two,place := .hand}]
    let s : State Text := {cards}
    let fact : DamageReceipt := ⟨⟨ref 0,.player .two,2⟩,true,some .one⟩
    let fired := recordEventOn book s.board s (.damageDealt [fact]) s.board
    let top ← put fired (some [1])
    let choosing ← replay book top passes
    guard (Play.decision choosing book == .selectObject .two [ref 1,ref 2])
    guard ((play? book choosing (.selectObject .one (ref 1))).isNone)
    let first ← play? book choosing (.selectObject .two (ref 1))
    let second ← play? book choosing (.selectObject .two (ref 2))
    return (first.cards.map Card.place,second.cards.map Card.place)) =
      some ([.battlefield .one,.graveyard,.hand],[.battlefield .one,.hand,.graveyard]) := by decide +kernel

private theorem read_modify {α β : Type} (read : α → β) (edit : α → α) (same : ∀ x, read (edit x) = read x)
    (xs : List α) (n : Nat) : (xs.modify n edit).map read = xs.map read := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => cases n <;> simp [same,ih]

/-- CR 700.2f. Every spell selection and every captured ability program in the
position is invariant under replacement of the targets of either stack kind. -/
theorem retarget_preserves_programs (s : State α) (id : StackId) (ts : List Target) :
    let after := s.setStackTargets id ts
    after.cards.map Card.chosenModes = s.cards.map Card.chosenModes ∧
    after.stackAbilities.map (·.ability.program) = s.stackAbilities.map (·.ability.program) := by
  cases id with
  | spell ref =>
    refine ⟨read_modify _ _ ?_ _ _, rfl⟩
    intro c
    split
    · dsimp only
      split <;> rfl
    · rfl
  | ability id =>
    refine ⟨rfl, ?_⟩
    simp only [State.setStackTargets,List.map_map]
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply]
    split <;> rfl

theorem copy_inherits_modes (s : State α) (face : Face α) (a : AbilityInstance α)
    (p : Player) (ts : List Target) (modes : ModeChoices) :
    ((s.putSpellCopy face p ts (modes := modes)).cards.getLast?).map Card.chosenModes = some modes ∧
    ((s.putAbilityCopy a p ts).stackAbilities.head?).map (·.ability.program) = some a.program :=
  ⟨s.putSpellCopy_modes face p ts none none 0 modes, s.putAbilityCopy_program a p ts⟩

-- Both waiting and chosen programs round-trip. A previous save used a single
-- body field and has the same meaning as an ordinary captured instruction body.
#guard (do
  let s := fire options
  let loaded ← (XMage.roundTripState s).toOption
  let stacked ← put loaded (some [2,1])
  let resumed ← (XMage.roundTripState stacked).toOption
  let a ← s.waiting.head?
  let old := Lean.Json.mkObj ((("body",Lean.toJson hit.body) ::
    (← (Lean.toJson a).getObj?.toOption).toList.filter (·.1 != "program")))
  let decoded ← (Lean.fromJson? (α := AbilityInstance Text) old).toOption
  return s == loaded && stacked == resumed && decoded.program == .fixed hit.body) == some true

end Qedh.Tests.ModalAbilities
