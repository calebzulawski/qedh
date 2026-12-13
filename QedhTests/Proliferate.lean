import QedhTests.XMage

namespace Qedh.Tests.Proliferate
open Cards

set_option maxRecDepth 6500

private def r (slot : Nat) : Ref := ⟨slot,0⟩

private def card (face : Face Text) (owner : Player) (place : Place) (counters : List CounterKind := []) : Card Text :=
  {printed := face, owner, place, counters}

private def spell (instructions : List (Instruction [])) : Card Text :=
  card {name := "Proliferate spell", types := [.instant], abilities := [.text (.spell {instructions})]}
    .one (.stack .one)

private def observer (triggers : List Trigger) : Card Text :=
  card {name := "Observer",types := [.enchantment],abilities := triggers.map fun t => .text (.triggered t {})}
    .one (.battlefield .one)

private def passes : List Move := [.act .one .pass,.act .two .pass]

private def resolve (s : State Text) : Option (State Text) := replay book s passes

private def completed (s : State Text) : List ProliferateEvent := s.waiting.filterMap fun a =>
  match a.origin with | .trigger _ (.proliferated fact) _ => some fact | _ => none

private def placements (s : State Text) : List CounterReceipt := s.waiting.filterMap fun a =>
  match a.origin with | .trigger _ (.countersChanged change) _ => some change | _ => none

private def mixed : State Text :=
  let warded := {grizzlyBears with abilities := [.keyword .hexproof]}
  let monitor := observer [.proliferates .everyone,
    .either (.counters (.objects .any .everyone) none .placed) (.counters (.players .everyone) none .placed)]
  {playerCounters := ⟨[.energy],[.poison,.poison]⟩, cards := [
    spell [.proliferate],card warded .two (.battlefield .two) [.plusOne,.plusOne,.shield],
    card grizzlyBears .one (.battlefield .one),card grizzlyBears .two .exile [.plusOne],
    {card grizzlyBears .one (.battlefield .one) [.plusOne] with phasedOut := some ⟨.one,none⟩},monitor]}

/-- CR 701.34a. One untargeted choice can select a player and an opposing
permanent with hexproof. Each counter kind contributes a single placement. -/
theorem mixed_selection : (do
    let offer ← resolve mixed
    guard (offer.resolutionOffer? book == some ⟨some .one,.selectHolders {
      options := [.player .one,.player .two,.object (r 1)],requiresCounters := true}⟩ &&
      (play? book offer (.selectHolders .two [.player .two])).isNone &&
      (play? book offer (.selectHolders .one [.player .two,.player .two])).isNone &&
      (play? book offer (.selectHolders .one [.object (r 1).next])).isNone &&
      (play? book offer (.selectHolders .one [.object (r 2)])).isNone &&
      (play? book offer (.selectHolders .one [.object (r 3)])).isNone &&
      (play? book offer (.selectHolders .one [.object (r 4)])).isNone &&
      (play? book offer (.act .one .pass)).isNone)
    let done ← play? book offer (.selectHolders .one [.object (r 1),.player .two])
    return done.playerCounters == ⟨[.energy],[.poison,.poison,.poison]⟩ &&
      (done.board.lookup (r 1)).any (fun o => o.card.counters.count .plusOne == 3 &&
        o.card.counters.count .shield == 2) &&
      placements done == [⟨.player .two,.poison,2,3,some .one⟩,
        ⟨.object (r 1),.plusOne,2,3,some .one⟩,⟨.object (r 1),.shield,1,2,some .one⟩] &&
      completed done == [⟨.one,[.player .two,.object (r 1)]⟩]) = some true := by decide +kernel

#guard (do
  let offer ← resolve mixed
  let restored ← (XMage.roundTripState offer).toOption
  let original ← play? book offer (.selectHolders .one [.player .two,.object (r 1)])
  let reversed ← play? book restored (.selectHolders .one [.object (r 1),.player .two])
  return restored == offer && original == reversed) == some true

theorem empty_choice_completes : (do
    let offer ← resolve mixed
    let declined ← play? book offer (.selectHolders .one [])
    let unavailable ← resolve {cards := [spell [.proliferate,.changeLife .controller 1],
      observer [.proliferates .everyone]]}
    return (placements declined).isEmpty && completed declined == [⟨.one,[]⟩] &&
      declined.playerCounters == mixed.playerCounters && unavailable.resolutionPrompt.isNone &&
      unavailable.life.one == 21 && completed unavailable == [⟨.one,[]⟩]) = some true := by decide +kernel

theorem existing_counter_replacements : (do
    let rule : Face Text := {name := "Counter rules",types := [.enchantment],abilities := [.text (.staticRules {
      counterRules := [⟨.players .controller,some .energy,false,.multiplyPlacement 2⟩,
        ⟨.objects .any .everyone,some .shield,false,.forbidPlacement⟩]})]}
    let before : State Text := {playerCounters := ⟨[.energy],[]⟩, cards := [spell [.proliferate],
      card grizzlyBears .two (.battlefield .two) [.shield],card rule .one (.battlefield .one),
      observer [.proliferates .everyone]]}
    let offer ← resolve before
    let done ← play? book offer (.selectHolders .one [.player .one,.object (r 1)])
    return done.playerCounters.one == [.energy,.energy,.energy] &&
      (done.board.lookup (r 1)).any (·.card.counters == [.shield]) &&
      completed done == [⟨.one,[.player .one,.object (r 1)]⟩]) = some true := by decide +kernel

/-- Each instruction in the activation offers its own subset. -/
theorem contagion_engine_proliferates_twice : (do
    let before : State Text := {
      mana := ⟨List.replicate 4 .colorless,[]⟩
      playerCounters := ⟨[.energy],[]⟩
      cards := [card Oracle.Builtin.cardContagionEngine .one (.battlefield .one),
        card grizzlyBears .two (.battlefield .two) [.plusOne],observer [.proliferates .everyone]]}
    let activated ← play? book before (.act .one (.activate (r 0) 1 []) {spent := List.replicate 4 .colorless})
    let first ← resolve activated
    guard (first.resolutionOffer? book == some ⟨some .one,.selectHolders {
      options := [.player .one,.object (r 1)],requiresCounters := true}⟩)
    let second ← play? book first (.selectHolders .one [.object (r 1)])
    guard (second.resolutionOffer? book == first.resolutionOffer? book && completed second == [⟨.one,[.object (r 1)]⟩] &&
      (play? book second (.act .one .pass)).isNone)
    let done ← play? book second (.selectHolders .one [.player .one])
    return done.resolutionPrompt.isNone && done.playerCounters.one == [.energy,.energy] &&
      (done.board.lookup (r 1)).any (·.card.counters == [.plusOne,.plusOne]) &&
      completed done == [⟨.one,[.object (r 1)]⟩,⟨.one,[.player .one]⟩]) = some true := by decide +kernel

theorem volt_charge_deals_damage_first : (do
    let initial : State Text := {playerCounters := ⟨[],[.poison]⟩,cards := [
      card Oracle.Builtin.cardVoltCharge .one (.stack .one [.player .two]),observer [.proliferates .controller]]}
    let offer ← resolve initial
    guard (offer.life.two == 17 && completed offer == [] && offer.resolutionOffer? book == some ⟨some .one,
      .selectHolders {options := [.player .two],requiresCounters := true}⟩)
    let done ← play? book offer (.selectHolders .one [.player .two])
    return done.playerCounters.two == [.poison,.poison] && completed done == [⟨.one,[.player .two]⟩]) =
    some true := by decide +kernel

end Qedh.Tests.Proliferate
