import QedhTests.XMage

namespace Qedh.Tests.SpecialActions
open Cards

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot,generation⟩
private def card (face : Face Text) (place : Place) (owner := Player.one) : Card Text :=
  {printed := face, place, owner}
private def sorcery (abilities : List (Ability Text)) : Face Text :=
  {name := "Spell", types := [.sorcery], cost := some {generic := 5}, abilities}
private def permanent (abilities : List (Ability Text)) : Face Text :=
  {name := "Artifact", types := [.artifact], abilities}
private def useCard (slot index : Nat) := Action.special (.fromAbility (r slot) index)
private def runSpecial (s : State Text) (p : Player) (a : SpecialAction) := do
  let m ← Play.prepareSpecialMove? book s p a
  play? book s m
private def payOne : Payment := {taps := [(r 1,.colored .green)], spent := [.colored .green]}
private def place? (s : State Text) (slot : Nat) := (s.cards[slot]?).map (·.place)

private def landGrant : Face Text := permanent [.text (.staticRules {
  playLandsFrom := [{zone := .ofActor .graveyard}, {zone := .actorsLibrary, topOnly := true}],
  additionalLandPlays := 1})]

private def lands : State Text := {cards := [card landGrant (.battlefield .one), card forest .graveyard,
  card forest .graveyard .two, card forest .library, {card forest .library with position := 1}, card forest .hand]}

theorem land_origin_and_allowance :
    isLegal book lands .one (.playLand (r 1)) ∧ ¬ Legal book lands .one (.playLand (r 2)) ∧
    isLegal book lands .one (.playLand (r 3)) ∧ ¬ Legal book lands .one (.playLand (r 4)) ∧
    (do
      let st ← play? book lands (.act .one (.playLand (r 1)))
      let lost := st.moveToTop (r 0) .graveyard
      let next ← play? book st (.act .one (.playLand (r 5)))
      return (st.landsPlayed .one, st.stack.isEmpty, isLegal book lost .one (.playLand (r 5)),
        next.landsPlayed .one, isLegal book next .one (.playLand (r 3))))
      = some (1,true,false,2,false) := by decide

theorem putting_a_land_does_not_use_a_play :
    ((enterBattlefield? book lands (r 5) .one).map (fun s => s.landsPlayed .one)) = some 0 := by decide

private def artifactLand := {forest with types := [.artifact,.land], cost := some {}}
theorem land_with_other_types :
    let s : State Text := {cards := [card artifactLand .hand]}
    Legal book s .one (.playLand (r 0)) ∧ ¬ Legal book s .one (.cast (r 0) []) := by decide

theorem land_type_inventory :
    LandType.all.length = 17 ∧ (LandType.all.map LandType.subtype).Nodup ∧
    ∀ t : LandType, t ∈ LandType.all := by
  refine ⟨by decide,by decide,?_⟩
  intro t
  cases t with
  | basic b => cases b <;> decide
  | _ => decide

theorem intrinsic_land_mana :
    let s : State Text := {cards := [card {forest with abilities := [], subtypes :=
      [.plains,.island,.swamp,.mountain,.forest]} (.battlefield .one)]}
    (s.board.lookup (r 0)).map (·.values.face.tapMana) =
      some [.colored .white,.colored .blue,.colored .black,.colored .red,.colored .green] := by decide

theorem land_type_and_supertype :
    forest.isBasicLand ∧ !({forest with supertypes := []}.isBasicLand) ∧
    !({forest with types := [.creature]}.isBasicLand) := by decide

theorem changing_land_types :
    let land := {forest with
      types := [.land,.creature], subtypes := [.named "Dryad",.forest,.named "Gate"]
      supertypes := [.snow], abilities := [.keyword .reach]}
    let copied : Effect Text := {layer := .copy, selector := .ref (r 0), change := .copyFace land, timestamp := 2}
    let typing : Effect Text := {
      layer := .typeLine, selector := .ref (r 0)
      change := .landTypes (.setBasic .island [.swamp]), timestamp := 3}
    let granted : Effect Text := {layer := .ability, selector := .ref (r 0), change := .grantKeyword .flying, timestamp := 1}
    let s : State Text := {cards := [card forest (.battlefield .one)],effects := [granted,typing,copied]}
    let added := {s with effects := [copied,{typing with change := .landTypes (.add [.basic .island,.cave])}]}
    (do
      let o ← s.board.lookup (r 0)
      let a ← added.board.lookup (r 0)
      guard (o.values.face.types == [.land,.creature] && o.values.face.supertypes == [.snow])
      guard (o.values.face.subtypes == [.named "Dryad",.island,.swamp] && o.values.face.keywords == [.flying])
      guard (a.values.face.subtypes == [.named "Dryad",.forest,.named "Gate",.island,.named "Cave"])
      return (o.values.face.tapMana,a.values.face.keywords,a.values.face.tapMana)) =
      some ([.colored .blue,.colored .black],[.reach],[.colored .green,.colored .blue]) := by decide

private def discardText : Ability Text := .text (.specialAction .discardSelf)
private def answering : State Text where
  cards := [card (permanent [discardText]) .hand .two, card (sorcery []) (.stack .one)]
  window := .priority .two
  step := .upkeep
  passed := true

/-- CR 116.2e. The discard is available on the opponent's turn with a spell
on the stack. Priority returns to the same player and the spell is still there. -/
theorem discard_at_instant_timing :
    (play? book answering (.act .two (useCard 0 0))).map (fun s =>
      (place? s 0, s.stack.map StackObject.id, s.window, s.passed)) =
        some (some .graveyard,[.spell (r 1)],.priority .two,false) ∧
    ¬ Legal book answering .one (useCard 0 0) ∧
    ¬ Legal book {answering with window := .resolving} .two (useCard 0 0) ∧
    ¬ Legal book {answering with life := ⟨0,20⟩} .two (useCard 0 0) ∧
    play? book answering (.act .two (useCard 0 0) payOne) = none := by decide

theorem discard_requires_a_card :
    let token := {card forest .hand with kind := .token}
    let s : State Text := {cards := token :: List.replicate 8 (card forest .hand), step := .cleanup, window := .turnAction}
    Legal book s .one (.discard [r 1]) ∧ ¬ Legal book s .one (.discard [r 0]) ∧
    s.discardCard (r 0) = s := by decide

private def plot : Ability Text := .text (.specialAction (.plot {generic := 1}))
private def burn : Ability Text := .text (.spell (AbilityBody.withTarget .player fun who => [.changeLife (.target who) (-3)]))
private def plotting : State Text := {cards := [card (sorcery [plot,burn]) .hand,card forest (.battlefield .one)]}
private def plotted := runSpecial plotting .one (.fromAbility (r 0) 0)

theorem plot_payment_and_timing :
    plotted.map (fun s => (place? s 0,s.cards[0]?.bind (·.plottedOn),s.cards[1]?.map (·.tapped), s.stack.isEmpty)) =
        some (some .exile,some 1,some true,true) ∧
    play? book plotting (.act .one (useCard 0 0)) = none ∧
    ¬ Legal book {plotting with step := .beginCombat} .one (useCard 0 0) ∧
    ¬ Legal book {plotting with cards := plotting.cards ++ [card (sorcery []) (.stack .two)]} .one (useCard 0 0) := by decide

theorem cast_plotted :
    (do
      let s ← plotted
      let later := {s with turn := s.turn + 2}
      let cast := Action.cast (r 0 1) [.player .two] .plotted
      let m ← Play.prepareCast? book later .one (r 0 1) [.player .two] .plotted
      let done ← replay book later [m,.act .one .pass,.act .two .pass]
      guard (!isLegal book s .one cast && !isLegal book later .one (.cast (r 0 1) [] .plotted))
      guard (!isLegal book later .one (.cast (r 0 1) [.player .two]) && !isLegal book later .two cast)
      return (done.life .two, place? done 0, done.cards[0]?.bind (·.plottedOn))) =
      some (17,some .graveyard,none) := by decide

theorem plot_granted_in_a_different_zone :
    let grant : Ability Text := .text (.scoped (.only [.graveyard]) (.specialAction (.plot {})))
    let s : State Text := {cards := [card (sorcery [grant]) .graveyard]}
    (runSpecial s .one (.fromAbility (r 0) 0)).map (fun st => (place? st 0,st.cards[0]?.bind (·.plottedOn))) =
      some (some .exile,some 1) := by decide

theorem spell_copy_inherits_casting_choice :
    (do
      let s ← plotted
      let later := {s with turn := 3}
      let stacked ← play? book later (.act .one (.cast (r 0 1) [.player .two] .plotted))
      let copied ← copyStackSpell? book stacked (r 0 2) .two
      return (copied.cards[0]?.bind (·.castingChoice), copied.cards[2]?.bind (·.castingChoice),
        copied.cards[2]?.map (·.kind))) =
      some (some (.byAction .plotted),some (.byAction .plotted),some .spellCopy) := by decide

theorem plotted_by_an_effect :
    let mark := AbilityBody.withTarget (.object (.inZone .exile)) fun t => [.becomePlotted (.target t)]
    let s : State Text := {cards := [card (sorcery [.text (.spell mark)]) (.stack .one [.object (r 1)]),
      card (sorcery []) .exile]}
    (do
      let done ← replay book s [.act .one .pass, .act .two .pass]
      let later := {done with turn := 3}
      return (isLegal book (later.markPlotted (r 1)) .one (.cast (r 1) [] .plotted),
        isLegal book (later.moveToTop (r 1) .exile) .one (.cast (r 1 1) [] .plotted))) = some (true,false) := by decide

private def suspendedCard : Face Text :=
  {sorcery [.text (.specialAction (.suspend 3 {generic := 1})),
      .text (.spell (AbilityBody.withTarget (.object (.hasType .creature)) fun t => [.destroyTarget t]))]
    with cost := none}
private def suspending : State Text := {cards := [card suspendedCard .hand,card forest (.battlefield .one)]}

theorem suspend_begins_cast_check :
    ¬ Legal book suspending .one (.cast (r 0) []) ∧
    ¬ Legal book {suspending with step := .upkeep} .one (useCard 0 0) ∧
    (do
      let done ← runSpecial suspending .one (.fromAbility (r 0) 0)
      let exiled ← done.board.lookup (r 0 1)
      let cleared := done.edit (r 0 1) fun c => c.changeCounters .time (-3)
      return (exiled.zone, exiled.card.counters.count .time, exiled.isSuspended book,
        (cleared.board.lookup (r 0 1)).any (·.isSuspended book),done.stack.isEmpty)) =
      some (.exile,3,true,false,true) := by decide

theorem suspend_respects_cast_prohibitions :
    let veto := permanent [.text (.staticRules {prohibitions := [.cast (.inZone .spell .actorsHand)]})]
    ¬ Legal book {suspending with cards := suspending.cards ++ [card veto (.battlefield .two)]} .one (useCard 0 0) := by decide

private def landInstruction (optional : Bool) : Face Text :=
  sorcery [.text (.spell (AbilityBody.withTarget (.object (.inZone .exile)) fun t =>
    [.playLand .controller t optional, .changeLife .controller 2]))]
private def resolvingLand (optional : Bool) : State Text :=
  {cards := [card (landInstruction optional) (.stack .one [.object (r 1)]),card forest .exile],step := .upkeep}
private def passBoth (s : State Text) := replay book s [.act .one .pass,.act .two .pass]

theorem play_land_during_resolution :
    (do
      let prompt ← passBoth (resolvingLand true)
      let played ← play? book prompt (.chooseLandPlay .one true)
      let declined ← play? book prompt (.chooseLandPlay .one false)
      guard (Play.decision prompt == .playLand .one (r 1) && prompt.life .one == 20)
      guard ((play? book prompt (.chooseLandPlay .two true)).isNone)
      guard (declined.landsPlayed .one == 0 && place? declined 1 == some .exile)
      return (played.landsPlayed .one,place? played 1,played.life .one)) =
      some (1,some (.battlefield .one),22) := by decide

theorem land_instruction_honors_turn_and_limit :
    let s := resolvingLand false
    (passBoth s).map (fun t => (t.landsPlayed .one,place? t 1)) = some (1,some (.battlefield .one)) ∧
    (passBoth {s with landsPlayed := ⟨1,0⟩}).map (fun t => (t.life .one,place? t 1)) = some (22,some .exile) ∧
    (passBoth {s with active := .two}).map (fun t => (t.life .one,place? t 1)) = some (22,some .exile) := by decide

private def snapshotResume : Bool := (do
  let s ← plotted
  let saved ← (XMage.decodeState (Lean.toJson s)).toOption
  guard (saved == s)
  return isLegal book {saved with turn := 3} .one (.cast (r 0 1) [.player .two] .plotted)) == some true

#guard snapshotResume

private def oldStaticText : Bool := (do
  let rules : StaticRules := {castPermissions := [{condition := .sameObject}]}
  let fields ← (Lean.toJson rules).getObj?.toOption
  let legacy := Lean.Json.mkObj (fields.toList.filter fun (k,_) => !["playLandsFrom","additionalLandPlays"].contains k)
  return (← (Lean.fromJson? (α := StaticRules) legacy).toOption) == rules) == some true

#guard oldStaticText
#guard (Lean.fromJson? (α := Action) (Lean.Json.mkObj [("playLand",Lean.Json.mkObj [("card",Lean.toJson (r 0))])])).toOption == some (.playLand (r 0))
#guard (Lean.fromJson? (α := Action) (Lean.Json.mkObj [("cast",Lean.Json.mkObj [("spell",Lean.toJson (r 0)),("targets",.arr #[])])])).toOption == some (.cast (r 0) [])

end Qedh.Tests.SpecialActions
