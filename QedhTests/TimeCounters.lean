import Qedh.Play
import Qedh.Cards

namespace Qedh.Tests.TimeCounters
open Cards

private def r (generation : Nat := 0) : Ref := ⟨0, generation⟩
private def card (abilities : List (Ability Text)) (place : Place) : Card Text :=
  {printed := {grizzlyBears with abilities}, owner := .one, place}
private def passes := [Move.act .one .pass, .act .two .pass]
private def resolveWaiting (s : State Text) : Option (State Text) :=
  replay book s (.stackTriggers .one (s.waiting.map fun a => .plain a.id) :: passes)
private def count (s : State Text) (ref : Ref) (kind : CounterKind) : Option Nat :=
  (s.countersAt? (.object ref)).map (·.count kind)
private def changeTime (s : State Text) (ref : Ref) (amount : Int) : State Text :=
  changeCounterBatch book s.board s [⟨.object ref, .time, amount, some .one, true⟩]

theorem fading_removes_last_before_sacrificing : (do
    let initial : State Text := {cards := [card (Ability.fading 1) .hand]}
    let entered := enterBattlefield book initial (r 0) .one
    guard (count entered (r 1) .fade == some 1)
    let first ← resolveWaiting (beginUpkeep book entered)
    guard (count first (r 1) .fade == some 0 && first.waiting.isEmpty)
    let second ← resolveWaiting (beginUpkeep book first)
    return (second.board.lookup (r 2)).any (·.zone == .graveyard .one)) = some true := by decide +kernel

theorem fade_removal_and_exact_cost : (do
    let prohibition := fun effectsOnly =>
      Ability.text (.staticRules {counterRules := [⟨.thisObject, some .fade, effectsOnly, .forbidRemoval⟩]})
    let one : Ability Text := .text (.activated {removeCountersFromSource := [(.fade, 1)]} {})
    let two : Ability Text := .text (.activated {removeCountersFromSource := [(.fade, 2)]} {})
    let enter := fun effectsOnly => enterBattlefield book
      {cards := [card ([one, two, prohibition effectsOnly] ++ Ability.fading 1) .hand]} (r 0) .one
    let entered := enter true
    let byEffect := changeCounterBatch book entered.board entered [⟨.object (r 1), .fade, -1, some .one, true⟩]
    guard (count byEffect (r 1) .fade == some 1)
    guard (!isLegal book entered .one (.activate (r 1) 1 []))
    guard ((Play.prepareActivation? book entered .one (r 1) 1 []).isNone)
    let move ← Play.prepareActivation? book entered .one (r 1) 0 []
    let paid ← play? book entered move
    let upkeepPaid ← resolveWaiting (beginUpkeep book entered)
    let faded ← resolveWaiting (beginUpkeep book (enter false))
    return count paid (r 1) .fade == some 0 && paid.stack.length == 1 &&
      count upkeepPaid (r 1) .fade == some 0 &&
      (faded.board.lookup (r 2)).any (·.zone == .graveyard .one)) = some true := by decide +kernel

theorem multiple_vanishing_instances : (do
    let abilities := Ability.vanishing (some 1) ++ Ability.vanishing (some 1) ++ Ability.vanishing
    let initial : State Text := {cards := [card abilities .hand]}
    let entered := enterBattlefield book initial (r 0) .one
    guard (count entered (r 1) .time == some 2)
    let upkeep := beginUpkeep book entered
    guard (upkeep.waiting.map (·.index) == [1, 4, 6])
    let stacked ← play? book upkeep (.stackTriggers .one [.plain 0, .plain 1, .plain 2])
    let first ← replay book stacked passes
    guard (count first (r 1) .time == some 1 && first.waiting.isEmpty)
    let second ← replay book first passes
    guard (second.waiting.map (·.index) == [2, 5, 7] && count second (r 1) .time == some 0)
    let restored := changeTime second (r 1) 1
    let sacrificed ← resolveWaiting restored
    return (sacrificed.board.lookup (r 2)).any (·.zone == .graveyard .one)) = some true := by decide +kernel

theorem vanishing_rechecks_and_counter_cessation : (do
    let initial : State Text := {cards := [card (Ability.vanishing (some 1)) .hand]}
    let entered := enterBattlefield book initial (r 0) .one
    let upkeep := beginUpkeep book entered
    let stacked ← play? book upkeep (.stackTriggers .one [.plain 0])
    let zero := changeTime stacked (r 1) (-1)
    let [item] := zero.stack | none
    return !item.interveningIfHolds zero book && (item.resolutionText? book zero).isNone &&
      zero.waiting.length == 1 && (exileTogether book entered [r 1]).waiting.isEmpty) =
    some true := by decide +kernel

private def suspend : Ability Text := .text (.specialAction (.suspend 1 {}))

private def offered : Option (State Text) := do
  let initial : State Text := {cards := [{card [suspend] .hand with printed :=
    {grizzlyBears with cost := none, abilities := [suspend]}}]}
  let exiled ← play? book initial (.act .one (.special (.fromAbility (r 0) 0)))
  let [upkeep] := (beginUpkeep book exiled).waiting | none
  guard (upkeep.source == r 1)
  let afterUpkeep ← resolveWaiting (beginUpkeep book exiled)
  guard (count afterUpkeep (r 1) .time == some 0 && afterUpkeep.waiting.length == 1)
  resolveWaiting afterUpkeep

private def hasty (s : State Text) (ref : Ref) : Bool :=
  (s.board.lookup ref).any (·.values.face.keywords.contains .haste)

theorem suspend_optional_cast : (do
    let s ← offered
    let offer ← s.resolutionOffer? book
    guard (offer.actor == some .one && offer.request == .castOfferedCard (r 1) .exile .front
      .withoutManaCost (.grantKeywordWhileControlled (.hasType .creature) .haste))
    let declined ← play? book s (.castOfferedCard .one none)
    let cast ← play? book s (.castOfferedCard .one (some []))
    let permanent ← replay book cast passes
    return (declined.board.lookup (r 1)).any (·.zone == .exile) && declined.stack.isEmpty &&
      hasty cast (r 2) && hasty permanent (r 3) &&
      (permanent.board.lookup (r 3)).any (·.zone == .battlefield)) = some true := by decide +kernel

private def stealAndReturn (s : State Text) (ref : Ref) : State Text × State Text :=
  let lost := s.observeGameTransition {s with effects := s.effects ++ [{
    layer := .control, change := .setController .two, selector := .ref ref,
    timestamp := s.nextEffectTimestamp}]} book
  let returned := lost.observeGameTransition
    {lost with effects := lost.effects.filter (·.change != .setController .two)} book
  (lost, returned)

theorem suspend_haste_ends_on_control_loss : (do
    let s ← offered
    let cast ← play? book s (.castOfferedCard .one (some []))
    let (stolenSpell, returnedSpell) := stealAndReturn cast (r 2)
    let afterReturn ← replay book returnedSpell passes
    let permanent ← replay book cast passes
    let (stolenPermanent, returnedPermanent) := stealAndReturn permanent (r 3)
    return hasty cast (r 2) && hasty permanent (r 3) &&
      (stolenSpell.board.lookup (r 2)).any (·.values.controller == some .two) &&
      (stolenPermanent.board.lookup (r 3)).any (·.values.controller == some .two) &&
      !hasty returnedSpell (r 2) && !hasty afterReturn (r 3) && !hasty returnedPermanent (r 3)) =
    some true := by decide +kernel

theorem suspend_uses_alternative_cost_and_additions : (do
    let extra : Ability Text := .text (.staticRules {costRules :=
      [{onlySelf := true, change := .additional {life := 1} false}]})
    let initial : State Text := {cards := [{
      printed := {
        name := "Suspended spell", types := [.sorcery], abilities := [suspend, extra]
        cost := some {generic := 4, symbols := [.variable]} }
      owner := .one, place := .exile, counters := [.time]}]}
    let s ← resolveWaiting (changeTime initial (r 0) (-1))
    guard ((play? book s (.castOfferedCard .one (some []) (choices := {x := 1}))).isNone)
    let cast ← play? book s (.castOfferedCard .one (some []))
    let o ← cast.board.lookup (r 1)
    return cast.life.one == 19 && o.card.announcedX == 0 && !hasty cast (r 1) &&
      o.card.castingChoice == some (.byInstruction .withoutManaCost)) = some true := by decide +kernel

theorem suspend_rechecks_live_exile_source : (do
    let rules : Rulebook Text := {
      entries := [(.growth, .specialAction (.suspend 1 {}))], unique := by decide }
    let initial : State Text := {cards := [{
      card [.named .growth] .exile with counters := [.time]}]}
    let upkeep := beginUpkeep rules initial
    let stacked ← play? rules upkeep (.stackTriggers .one [.plain 0])
    let stripped := stacked.observeGameTransition {stacked with effects := [{
      layer := .ability, selector := .ref (r 0), change := .setAbilities [], timestamp := 1}]} rules
    let checked ← replay rules stripped passes
    let last := changeCounterBatch rules initial.board initial [⟨.object (r 0), .time, -1, some .one, true⟩]
    let fired ← play? rules last (.stackTriggers .one [.plain 0])
    let returned := (fired.moveToTop (r 0) .hand).moveToTop (r 1) .exile
    let missed ← replay rules returned passes
    return count checked (r 0) .time == some 1 && checked.waiting.isEmpty &&
      missed.resolutionPrompt.isNone && (missed.board.lookup (r 2)).any (·.zone == .exile)) =
    some true := by decide +kernel

theorem suspend_land_checks_play_allowance : (do
    let initial : State Text := {cards := [{
      printed := {forest with abilities := [suspend]}, owner := .one, place := .exile, counters := [.time]}]}
    let fired := changeTime initial (r 0) (-1)
    let offer ← resolveWaiting fired
    let choice ← offer.resolutionOffer? book
    guard (choice.request == .playLand (r 0))
    let land ← play? book offer (.chooseLandPlay .one true)
    let noPlay ← resolveWaiting (changeTime {initial with landsPlayed := ⟨1, 0⟩} (r 0) (-1))
    return land.landsPlayed .one == 1 && (land.board.lookup (r 1)).any (·.zone == .battlefield) &&
      noPlay.resolutionPrompt.isNone && (noPlay.board.lookup (r 0)).any (·.zone == .exile)) =
    some true := by decide +kernel

end Qedh.Tests.TimeCounters
