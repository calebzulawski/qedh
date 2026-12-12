import Qedh.Play
import QedhTests.XMage.Snapshot

namespace Qedh.Tests.UpkeepCosts
open Cards

private def r (slot : Nat) (generation : Nat := 0) : Ref := ⟨slot, generation⟩
private def body (abilities : List (Ability Text)) (place : Place := .battlefield .one) : Card Text :=
  {printed := {grizzlyBears with abilities}, owner := .one, place}
private def passes (p : Player := .one) := [Move.act p .pass, .act p.opponent .pass]
private def resolveWaiting (s : State Text) : Option (State Text) :=
  replay book s (.stackTriggers s.active (s.waiting.map fun a => .plain a.id) :: passes s.active)
private def age (s : State Text) (ref : Ref := r 0) : Option Nat :=
  (s.countersAt? (.object ref)).map (·.count .age)

theorem independent_upkeeps_share_age : (do
    let upkeep : Ability Text := .cumulativeUpkeep (.resources {life := 1})
    let initial : State Text := {cards := [body [upkeep, upkeep]]}
    let fired := beginUpkeep book initial
    guard (fired.waiting.map (·.index) == [0, 1])
    let first ← resolveWaiting fired
    guard (age first == some 1 && first.life.one == 20 &&
      (first.resolutionOffer? book).any (·.request == .payCost .optional (.resources {life := 1})))
    let paid ← play? book first (.answerCost .one (some {}))
    let second ← replay book paid (passes)
    guard (age second == some 2 && (second.resolutionOffer? book).any
      (·.request == .payCost .optional (.resources {life := 2})))
    let paidBoth ← play? book second (.answerCost .one (some {}))
    let declined ← play? book second (.answerCost .one none)
    return paidBoth.life.one == 17 && age paidBoth == some 2 && declined.life.one == 19 &&
      (declined.board.lookup (r 0 1)).any (·.zone == .graveyard .one)) = some true := by decide +kernel

theorem cumulative_upkeep_hybrid_and_replaced_placement : (do
    let white := Mana.colored .white
    let blue := Mana.colored .blue
    let hybrid := ManaSymbol.hybrid (.unit white) (.unit blue)
    let doubling : Ability Text := .text (.staticRules {counterRules :=
      [⟨.thisObject, some .age, true, .multiplyPlacement 2⟩]})
    let upkeep : Ability Text := .cumulativeUpkeep (.resources {mana.symbols := [hybrid]})
    let land := fun mana => ({
      printed := {forest with subtypes := [], abilities := [.tapForMana mana]}
      owner := .one
      place := .battlefield .one } : Card Text)
    let initial : State Text := {cards := [{body [upkeep, doubling] with counters := [.age]},
      land white, land blue, land white]}
    let offered ← resolveWaiting (beginUpkeep book initial)
    guard (age offered == some 3)
    let whiteChoice := SymbolPayment.mana (.unit white)
    let blueChoice := SymbolPayment.mana (.unit blue)
    let payment : Payment := {taps := [(r 1, white), (r 2, blue), (r 3, white)], spent := [white, blue, white]}
    guard ((play? book offered (.answerCost .one (some payment) [whiteChoice, blueChoice])).isNone)
    let paid ← play? book offered (.answerCost .one (some payment) [whiteChoice, blueChoice, whiteChoice])
    return age paid == some 3 && paid.mana.one.isEmpty &&
      [1, 2, 3].all (fun slot => paid.tapStatus? (r slot) == some true)) = some true := by decide +kernel

theorem cumulative_upkeep_can_pay_zero : (do
    let blocked : Ability Text := .text (.staticRules {counterRules :=
      [⟨.thisObject, some .age, true, .forbidPlacement⟩]})
    let upkeep : Ability Text := .cumulativeUpkeep (.resources {life := 1})
    let initial : State Text := {cards := [body [blocked, upkeep]]}
    let offered ← resolveWaiting (beginUpkeep book initial)
    guard ((offered.resolutionOffer? book).any (·.request == .payMana {}) && age offered == some 0)
    let kept ← play? book offered (.answerCost .one (some {}))
    let declined ← play? book offered (.answerCost .one none)
    return age kept == some 0 && kept.life.one == 20 &&
      (declined.board.lookup (r 0 1)).any (·.zone == .graveyard .one)) = some true := by decide +kernel

theorem cumulative_upkeep_sacrifices_are_all_or_nothing : (do
    let payment := ZoneCost.choose .sacrifice (.hasType .creature)
    let upkeep : Ability Text := .cumulativeUpkeep (.zonePayments [payment])
    let initial : State Text := {cards := [
      {body [upkeep] with counters := [.age]}, body [], {body [] with counters := [.finality]}]}
    let offered ← resolveWaiting (beginUpkeep book initial)
    guard ((offered.resolutionOffer? book).any (·.request == .payCost .optional (.zonePayments (r 0) [payment, payment])))
    let answer := fun picks => Move.answerCost .one (some {}) (zonePayments := picks)
    guard ((play? book offered (answer [(0, r 1)])).isNone &&
      (play? book offered (answer [(0, r 1), (1, r 1)])).isNone)
    let paid ← play? book offered (answer [(1, r 2), (0, r 1)])
    let sourcePaid ← play? book offered (answer [(0, r 0), (1, r 1)])
    return age paid == some 2 && (paid.board.lookup (r 1 1)).any (·.zone == .graveyard .one) &&
      (paid.board.lookup (r 2 1)).any (·.zone == .exile) &&
      (sourcePaid.board.lookup (r 0 1)).any (·.zone == .graveyard .one)) = some true := by decide +kernel

theorem mandatory_move_cost_checks_available_assignments : (do
    let price : ResolutionCost [] := .zonePayments [.choose .sacrifice (.hasType .land)]
    let source : Ability Text := .text (.triggered (.begins .controller (.step .upkeep))
      {instructions := [.ifPaysCost .controller .mandatory price (.changeLife .controller 3) .nothing]})
    let land : Card Text := {printed := forest, owner := .one, place := .battlefield .one}
    let ask := fun (others : List (Card Text)) =>
      resolveWaiting (beginUpkeep book {cards := body [source] :: others})
    let possible ← ask [land]
    guard ((play? book possible (.answerCost .one none)).isNone)
    let paid ← play? book possible (.answerCost .one (some {}) (zonePayments := [(0, r 1)]))
    let impossible ← ask []
    let missed ← play? book impossible (.answerCost .one none)
    return paid.life.one == 23 && missed.life.one == 20) = some true := by decide +kernel

private def echo : Ability Text := .echo (.resources {mana.generic := 1})

theorem echo_uses_consecutive_actual_upkeeps : (do
    let green := Mana.colored .green
    let land : Card Text := {printed := forest, owner := .one, place := .battlefield .one}
    let schedule : Card Text := {
      printed := {name := "Additional upkeep", types := [.instant], abilities := [.text (.spell {
        instructions := [.addBeginningSteps .controller .afterCurrent [.upkeep]]})]},
      owner := .one, place := .exile}
    let initial : State Text := {cards := [body [echo] .hand, land, schedule], upkeepsStarted := ⟨4, 3⟩}
    let entered := enterBattlefield book initial (r 0) .one
    let first := beginUpkeep book entered
    guard (first.waiting.length == 1 && first.upkeepsStarted == ⟨5, 3⟩)
    let due ← resolveWaiting first
    let refused ← play? book due (.answerCost .one none)
    let paid ← play? book due (.answerCost .one (some {taps := [(r 1, green)], spent := [green]}))
    let scheduled ← replay book (paid.moveToTop (r 2) (.stack .one)) (passes)
    let second := Play.nextStep book scheduled
    return second.reason == .reached && second.state.step == .upkeep &&
      second.state.upkeepsStarted == ⟨6, 3⟩ && second.state.waiting.isEmpty &&
      (refused.board.lookup (r 0 2)).any (·.zone == .graveyard .one)) = some true := by decide +kernel

theorem echo_records_control_changes_from_static_effects : (do
    let old := {body [echo] with controlAcquired := ⟨some 1, none⟩, controlledSinceTurnBegan := some .one}
    let source := body [.continuous {selector := .ref (r 0), change := .gainControl}] .hand
    let initial : State Text := {cards := [old, {source with owner := .two}], upkeepsStarted := ⟨4, 3⟩}
    guard ((beginUpkeep book initial).waiting.isEmpty)
    let stolen := enterBattlefield book initial (r 1) .two
    let subject ← stolen.board.lookup (r 0)
    guard (subject.values.controller == some .two && subject.card.controlAcquired == ⟨some 1, some 3⟩ &&
      subject.card.controlledSinceTurnBegan.isNone)
    let theirUpkeep := beginUpkeep book {stolen with active := .two}
    guard (theirUpkeep.waiting.map (·.controller) == [.two])
    let returned := stolen.observeGameTransition (exileTogether book stolen [r 1 1]) book
    let ourUpkeep := beginUpkeep book returned
    let subject ← ourUpkeep.board.lookup (r 0)
    return subject.card.controlAcquired == ⟨some 4, some 3⟩ && ourUpkeep.waiting.map (·.controller) == [.one]) =
    some true := by decide +kernel

theorem untap_control_change_updates_both_histories : (do
    let grant : Ability Text := .continuous {
      selector := .ref (r 1), change := .gainControl, condition := some (.source (.neg .tapped))}
    let initial : State Text := {
      step := .untap, window := .turnAction, upkeepsStarted := ⟨4, 3⟩
      cards := [{body [grant] with tapped := true},
        {body [echo] (.battlefield .two) with owner := .two, controlledSinceTurnBegan := some .two}]}
    let after ← play? book initial .finishUntap
    let moved ← after.board.lookup (r 1)
    return moved.values.controller == some .one && moved.card.controlAcquired.one == some 4 &&
      !canTapSource .one moved && after.waiting.map (·.source) == [r 1]) = some true := by decide +kernel

theorem cumulative_upkeep_rechecks_the_source : (do
    let initial : State Text := {cards := [body [.cumulativeUpkeep (.resources {life := 1})]]}
    let upkeep := beginUpkeep book initial
    let stacked ← play? book upkeep (.stackTriggers .one [.plain 0])
    let left := exileTogether book stacked [r 0]
    let returned := enterBattlefield book left (r 0 1) .one
    let resolved ← replay book returned (passes)
    return age resolved (r 0 2) == some 0 && resolved.resolutionPrompt.isNone) = some true := by decide +kernel

#guard (do
  let upkeep := Ability.cumulativeUpkeep (.zonePayments [.choose .sacrifice (.hasType .creature)])
  let initial : State Text := {cards := [body [upkeep] .hand, body []], upkeepsStarted := ⟨4, 3⟩}
  let entered := enterBattlefield book initial (r 0) .one
  let offered ← resolveWaiting (beginUpkeep book entered)
  let saved ← (XMage.roundTripState offered).toOption
  let answer := Move.answerCost .one (some {}) (zonePayments := [(0, r 1)])
  let paid ← play? book saved answer
  return saved == offered && paid.upkeepsStarted == ⟨5, 3⟩ &&
    (paid.board.lookup (r 0 1)).any (fun o => o.card.controlAcquired.one == some 4) &&
    (paid.board.lookup (r 1 1)).any (·.zone == .graveyard .one)) == some true

end Qedh.Tests.UpkeepCosts
