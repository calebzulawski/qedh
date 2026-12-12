import QedhTests.XMage

namespace Qedh.Tests.ZonePayments
open Cards

private def r (slot : Nat) : Ref := ⟨slot,0⟩
private def passes : List Move := [.act .one .pass,.act .two .pass]
private def paymentBody : AbilityBody := {instructions := [
  .adjustLife .controller .gain (.powerOf (.mentioned (.zonePayment 0 .before))),
  .returnToHand (.one (.mentioned (.zonePayment 0 .after)))]}

private def permanent (cost : ActivationCost) (body : AbilityBody) : Card Text :=
  {printed := {name := "Cost witness", types := [.artifact], abilities := [.text (.activated cost body)]},
   owner := .one, place := .battlefield .one}

private def paying (marks : List CounterKind) : State Text :=
  {cards := [permanent {zoneCosts := [.choose .sacrifice (.hasType .creature)]} paymentBody,
    {printed := grizzlyBears, owner := .one, place := .battlefield .one, counters := marks}]}

private def activate (s : State Text) (answers : List (Nat × Ref)) :=
  play? book s (.act .one (.activate (r 0) 0 [] {zonePayments := answers}))

private def observe (s : State Text) := do
  let e ← s.stackAbilities.head?
  let [receipt] := (← e.ability.declaredCost).zoneChanges | none
  return (receipt.object,receipt.fromZone,receipt.destination,receipt.identity? .after)

private def follow (marks : List CounterKind) := do
  let paid ← activate (paying marks) [(0,r 1)]
  let fact ← observe paid
  let done ← replay book paid passes
  return (fact,(← done.cards[1]?).place,done.life.one)

private def followsToHand (marks : List CounterKind) (destination : Zone) : Bool :=
  follow marks == some ((r 1,.battlefield,destination,some (r 1).next),.hand,22)

/-- Both payments succeed. The actual destination is part of the receipt,
and the effect can move the first public successor in either case. -/
theorem follows_replaced_cost :
    followsToHand [] (.graveyard .one) = true ∧
    followsToHand [.finality] .exile = true := by decide +kernel

/-- A copy refers to the original payment, including the replacement. Moving
the object again makes both copies' action operand stale. Its former power
remains available to the instruction that asks for a number. -/
theorem copy_after_another_move : (do
    let paid ← activate (paying [.finality,.plusOne]) [(0,r 1)]
    let copied ← copyStackObject? book paid (.ability 0) .one none
    let moved := copied.moveToTop (r 1).next .graveyard
    let first ← replay book moved passes
    let second ← replay book first passes
    return (second.life.one,(← second.cards[1]?).place, second.stack.isEmpty)) =
      some (26,.graveyard,true) := by decide +kernel

/-- Discarding and exiling two different cards is one activation. Answers
identify cost occurrences even when the player pays in reverse printed order. -/
theorem checked_order_and_atomicity : (do
    let source := permanent {zoneCosts := [.choose .discard .any,.choose (.exileFrom .graveyard) .any]} {}
    let s : State Text := {cards := [source,{printed := forest, owner := .one, place := .hand},
      {printed := forest, owner := .one, place := .graveyard}]}
    let ok ← activate s [(1,r 2),(0,r 1)]
    let entry ← ok.stackAbilities.head?
    let changes := (← entry.ability.declaredCost).zoneChanges
    return (changes.map (fun c => (c.component,c.destination)), [
      (activate s []).isNone, (activate s [(0,r 1),(0,r 1)]).isNone,
      (activate s [(0,r 1),(1,r 1)]).isNone, (activate s [(0,r 1),(1,⟨2,4⟩)]).isNone])) =
      some ([(1,.exile),(0,.graveyard .one)],[true,true,true,true]) := by decide +kernel

/-- A land can tap for the mana and become eligible for a tap-sensitive
sacrifice. Paying solely from the preexisting pool leaves the same land ineligible. -/
theorem mana_changes_payment_eligibility : (do
    let source := permanent {mana := {exact := [.colored .green]},zoneCosts := [.choose .sacrifice .tapped]} {}
    let s : State Text := {cards := [source,{printed := forest,owner := .one,place := .battlefield .one}],
                           mana := ⟨[.colored .green],[]⟩}
    let choices : AnnouncementChoices := {zonePayments := [(0,r 1)]}
    let a := Action.activate (r 0) 0 [] choices
    let m ← Play.prepareActivation? book s .one (r 0) 0 [] choices
    let .act _ _ payment := m | none
    let done ← play? book s m
    return (isLegal book s .one a,(play? book s (.act .one a {spent := [.colored .green]})).isNone,
      payment.taps,(← done.cards[1]?).place)) =
      some (true,true,[(r 1,.colored .green)],.graveyard) := by decide +kernel

private def scavenger : Face Text :=
  {tarmogoyf with abilities := tarmogoyf.abilities ++ [.text (.scavenge {})]}

/-- CR 702.97a and the Fallout release notes. The number comes from the
graveyard even if the card's power is different in exile at resolution. -/
theorem scavenge_uses_previous_power : (do
    let s : State Text := {cards := [{printed := scavenger,owner := .one,place := .graveyard},
      {printed := grizzlyBears,owner := .one,place := .battlefield .one}]}
    let act := Action.activate (r 0) 1 [.object (r 1)]
    let paid ← play? book s (.act .one act)
    let oldPower := (s.board.lookup (r 0)).bind (·.stat? .power)
    let exilePower := (paid.board.lookup (r 0).next).bind (·.stat? .power)
    let done ← replay book paid passes
    return (isLegal book {s with step := .upkeep} .one act,
      isLegal book (s.edit (r 0) (fun c => {c with place := .hand})) .one act,
      oldPower,exilePower,(← done.cards[1]?).counters.count .plusOne)) =
      some (false,false,some 1,some 0,1) := by decide +kernel

#guard (do
  let s ← activate (paying [.finality]) [(0,r 1)]
  let loaded ← (XMage.roundTripState s).toOption
  return loaded == s && (observe loaded) == observe s) == some true

private def spellCard (changes : List CostAdjustment) (body : AbilityBody)
    (mana : PrintedManaCost := {}) : Card Text :=
  {printed := {name := "Spell",types := [.instant],cost := some mana,abilities := [
      .text (.staticRules {costRules := changes.map fun change => {change, onlySelf := true}}),
      .text (.spell body)]}, owner := .one,place := .hand}

/-- CR 601.2h–i, 603.10a. A creature sacrificed while casting observes its
own death. Its trigger is waiting while the spell's target is still in play. -/
theorem cast_collects_departing_observer : (do
    let body := AbilityBody.withTarget creatureSlot fun t => [.destroyTarget t]
    let observer := {grizzlyBears with abilities := [.text (.triggered (.dies (.hasType .creature)) {})]}
    let s : State Text := {cards := [
      spellCard [.additionalZone .sacrifice (.hasType .creature)] body,
      {printed := observer, owner := .one, place := .battlefield .one},
      {printed := grizzlyBears, owner := .two, place := .battlefield .two}]}
    let move ← Play.prepareCast? book s .one (r 0) [.object (r 2)] (choices := {zonePayments := [(0,r 1)]})
    let paid ← play? book s move
    let [trigger] := paid.waiting | none
    let .trigger _ (.died old) _ := trigger.origin | none
    return ((← paid.board.lookup (r 0).next).zone, (← paid.board.lookup (r 1).next).zone,
      (← paid.board.lookup (r 2)).zone, old, trigger.source, (← trigger.lastKnownSource).ref)) =
      some (.stack, .graveyard .one, .battlefield, r 1, r 1, r 1) := by decide +kernel

private def castWithSacrifice : Option (State Text) := do
  let s : State Text := {cards := [
    spellCard [.additionalZone .sacrifice (.hasType .creature)] paymentBody,
    {printed := grizzlyBears,owner := .one,place := .battlefield .one,counters := [.plusOne,.finality]}]}
  let choices : AnnouncementChoices := {zonePayments := [(0,r 1)]}
  let move ← Play.prepareCast? book s .one (r 0) (choices := choices)
  play? book s move

#guard (do
  let paid ← castWithSacrifice
  return (XMage.roundTripState paid).toOption == some paid) == some true

/-- CR 118.8d, 400.7j, 707.10. Both the original and its copy remember the
former power and the actual successor. Only the first to resolve can move it.
The additional cost leaves the printed mana value unchanged. -/
private def spellAndCopyFollowSacrifice : Option Bool := do
    let paid ← castWithSacrifice
    let spell ← paid.board.lookup (r 0).next
    let locked ← spell.card.declaredCost
    let copied ← copyStackObject? book paid (.spell spell.ref) .two none
    let first ← replay book copied passes
    let done ← replay book first (.stateBased [] :: passes)
    return spell.manaValue == 0 && locked.zoneChanges == [⟨0,.sacrifice,r 1,.battlefield,.exile,none⟩] &&
      done.life == ⟨23,23⟩ && (← done.cards[1]?).place == .hand && done.spellPaymentObjects.isEmpty

#guard spellAndCopyFollowSacrifice == some true

/-- CR 601.2g–h. A land can supply the mana that makes it a tapped permanent
eligible for sacrifice. A cast paid only with floating mana cannot use it. -/
theorem cast_pays_against_current_board : (do
    let green := Mana.colored .green
    let s : State Text := {cards := [
      spellCard [.additionalZone .sacrifice .tapped] {} {exact := [green]},
      {printed := forest,owner := .one,place := .battlefield .one}],mana := ⟨[green],[]⟩}
    let choices : AnnouncementChoices := {zonePayments := [(0,r 1)]}
    let action := Action.cast (r 0) [] .ordinary choices
    let .act _ _ pay ← Play.prepareCast? book s .one (r 0) (choices := choices) | none
    let bad : Payment := {spent := [green]}
    let .error refused := Play.act book s .one action bad | none
    let passed ← play? book s (.act .one .pass)
    let done ← play? book s (.act .one action pay)
    return isLegal book s .one action && refused.move == .act .one action bad &&
      passed.priorityHolder? book == some .two && passed.cards == s.cards && passed.mana == s.mana &&
      passed.stack.isEmpty && passed.waiting == s.waiting &&
      pay.taps == [(r 1,green)] && (← done.cards[1]?).place == .graveyard && done.mana.one == [green]) =
    some true := by decide +kernel

/-- Two additional costs can be paid in the chosen order. If the proposed
second payment reuses an old incarnation, the entire cast is rejected. -/
theorem cast_rejects_partial_payment : (do
    let s : State Text := {cards := [
      spellCard [.additionalZone .discard .any,.additionalZone (.exileFrom .graveyard) .any] {},
      {printed := forest,owner := .one,place := .hand},
      {printed := forest,owner := .one,place := .graveyard}]}
    let cast := fun answers => Action.cast (r 0) [] .ordinary {zonePayments := answers}
    let order := [(1,r 2),(0,r 1)]
    let paid ← play? book s (.act .one (cast order))
    let d ← (← paid.board.lookup (r 0).next).card.declaredCost
    let stale := cast [(0,r 1),(1,r 1)]
    return (d.zoneChanges.map (·.component),canProposeCast book s .one (r 0) [],
      isLegal book s .one (cast []),isLegal book s .one stale,(play? book s (.act .one stale)).isNone)) =
    some ([1,0],true,false,false,true) := by decide +kernel

/-- CR 118.8d and 118.9d. A free alternative still pays an externally
imposed cost, even when the permanent imposing it pays for the spell. -/
theorem free_cast_keeps_external_cost : (do
    let tax : Card Text := {
      owner := .one, place := .battlefield .one
      printed := {name := "Tax", types := [.artifact], abilities := [
        .text (.staticRules {costRules := [{change := .additionalZone .sacrifice (.hasType .artifact)}]})]}}
    let s : State Text := {cards := [spellCard [.alternative {}] {} {generic := 5},tax]}
    let choices : AnnouncementChoices := {alternative := some 0, zonePayments := [(0,r 1)]}
    let move ← Play.prepareCast? book s .one (r 0) (choices := choices)
    let paid ← play? book s move
    let spell ← paid.board.lookup (r 0).next
    let locked ← spell.card.declaredCost
    return spell.manaValue == 5 && locked.total.mana == {} && locked.paidAdditional ⟨r 1,0,0⟩ &&
      locked.paymentIdentity? 0 .after == some (r 1).next && (← paid.cards[1]?).place == .graveyard &&
      !(isLegal book s .one (.cast (r 0) [] .ordinary {alternative := some 0}))) =
    some true := by decide +kernel

end Qedh.Tests.ZonePayments
