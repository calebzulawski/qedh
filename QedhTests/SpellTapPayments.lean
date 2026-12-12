import QedhTests.XMage.Snapshot

namespace Qedh.Tests.SpellTapPayments
open Cards

private def r (slot : Nat) : Ref := ⟨slot, 0⟩
private def green := Mana.colored .green
private def card (face : Face Text) (place : Place := .battlefield .one) (owner := Player.one) : Card Text :=
  {printed := face, place, owner}
private def instant (abilities : List (Ability Text)) (cost : PrintedManaCost := {}) : Face Text :=
  {name := "Spell", types := [.instant], cost := some cost, abilities}
private def passes : List Move := [.act .one .pass, .act .two .pass]
private def locked (s : State Text) := s.cards[0]?.bind Card.declaredCost

set_option maxHeartbeats 1000000 in
/-- Each member may share a different color with the spell. Two elections
need disjoint groups, and each triggers a copy with its own retargeting. -/
theorem conspire_links_and_colors : (do
    let damage := AbilityBody.withTarget .player fun t => [.changeLife (.target t) (-1)]
    let face := {instant (Ability.conspire 0 ++ Ability.conspire 1 ++ [.text (.spell damage)]) with
      colors := [.red, .green]}
    let red := {grizzlyBears with colors := [.red], cost := none}
    let s : State Text := {cards := [card face .hand, card red, card grizzlyBears,
      card red, card grizzlyBears, card alphaMyr]}
    let prepare := fun keys groups => Play.prepareCast? book s .one (r 0) [.player .two]
      (choices := {spellAdditions := keys.map (⟨·, []⟩), spellTapPayments := groups})
    let groups := [(0,[r 1,r 2]), (1,[r 3,r 4])]
    let keys := [SpellAdditionKey.conspire 1, .conspire 0]
    guard ((prepare [.conspire 0] [(0,[r 1,r 5])]).isNone &&
      (prepare [.conspire 0] [(0,[r 1,r 1])]).isNone &&
      (prepare keys [(0,[r 1,r 2]), (1,[r 1,r 4])]).isNone)
    let only ← prepare [.conspire 1] (groups.take 1) >>= play? book s
    guard ((only.waiting.map AbilityInstance.index) == [3])
    let cast ← prepare keys groups >>= play? book s
    let d ← locked cast
    guard (d.tapPayments == [⟨0,[r 1,r 2]⟩,⟨1,[r 3,r 4]⟩] &&
      cast.waiting.map AbilityInstance.index == [1,3])
    let queued ← play? book cast (.stackTriggers .one (cast.waiting.map fun a => .plain a.id []))
    let done ← replay book queued (passes ++ [.chooseCopyTargets .one [.player .one]] ++ passes ++
      [.stateBased []] ++ passes ++ [.chooseCopyTargets .one [.player .two]] ++ passes ++
      [.stateBased []] ++ passes)
    return done.life == ⟨19,18⟩ && done.spellsCastThisTurn == ⟨1,0⟩) = some true := by decide +kernel

/-- Teamwork exposes a linked target only with the election. Its creatures
pay with signed total power and cannot also pay a convoke obligation. -/
theorem teamwork_target_and_convoke : (do
    let mark := AbilityBody.withTarget .player fun t => [.changeLife (.target t) 1]
    let face := instant [.keyword .convoke, .text (.castAddition (.teamwork 0 3)),
      .text (.spellIfPaid ⟨.specific (.teamwork 0), true⟩ mark)] {generic := 1}
    let s : State Text := {cards := [card face .hand, card grizzlyBears, card grizzlyBears,
      card {grizzlyBears with stats := some ⟨-1,2⟩}, card grizzlyBears]}
    let target := Target.player .one
    let choices : AnnouncementChoices := {
      spellAdditions := [⟨.teamwork 0, []⟩], spellTapPayments := [(0,[r 1,r 2,r 3])]}
    let prepare := fun ch ts => Play.prepareCast? book s .one (r 0) ts (choices := ch)
    guard ((prepare {} [target]).isNone && (prepare {} []).isSome &&
      (prepare choices []).isNone &&
      (prepare {choices with spellTapPayments := [(0,[r 1,r 3])]} [target]).isNone)
    let action := Action.cast (r 0) [target] .ordinary choices
    let reuse := fun order => play? book s (.act .one action
      {substitutions := [.convoke (r 1)], spellOrder := order})
    guard ((reuse [.tap 0,.mana]).isNone && (reuse []).isNone)
    let move ← prepare choices [target]
    let cast ← play? book s move
    let d ← locked cast
    let done ← replay book cast passes
    return done.life.one == 21 && d.convoked == [r 4] && d.tapPayments == [⟨0,[r 1,r 2,r 3]⟩]) =
    some true := by decide +kernel

/-- The same tap feeds both a general tap observer and an observer of
teamwork payment. An ordinary tap feeds only the general observer. -/
theorem teamwork_tap_observers : (do
    let teamwork := Trigger.tapsForTeamwork .thisObject
    let taps := Trigger.taps .thisObject
    let observer := {grizzlyBears with abilities := [
      .text (.triggered taps {}), .text (.triggered teamwork {})]}
    let spell := instant [.text (.castAddition (.teamwork 3 2))]
    let s : State Text := {cards := [card spell .hand, card observer]}
    let choices : AnnouncementChoices := {
      spellAdditions := [⟨.teamwork 3, []⟩], spellTapPayments := [(0,[r 1])]}
    let cast ← play? book s (.act .one (.cast (r 0) [] .ordinary choices))
    let cause := GameEvent.tappedForSpellCost (r 1) ⟨.one, (r 0).next, 0, some (.teamwork 3)⟩
    return cast.waiting.map AbilityInstance.origin == [.trigger taps cause, .trigger teamwork cause] &&
      (s.tapObjects [r 1] book).waiting.map AbilityInstance.origin == [.trigger taps (.tapped (r 1))]) =
    some true := by decide +kernel

/-- Harmonize locks the discount before paying either the sacrifice or
the tap. Its nominated creature must survive the mana-ability window
untapped, and either countering or resolving the spell exiles it. -/
theorem harmonize_locked_power_and_exit : (do
    let method := GraveyardCast.harmonize {mana := {generic := 3, exact := [green]}}
    let sacrifice : AbilityText := .staticRules {costRules := [
      {onlySelf := true, change := .additionalZone .sacrifice (.hasType .enchantment)}]}
    let face := instant [.graveyardCast method, .text sacrifice] {generic := 6}
    let elf := {grizzlyBears with abilities := [.tapForMana green, .keyword .haste]}
    let bonus : Face Text := {
      name := "Bonus", types := [.enchantment],
      abilities := [.continuous {selector := .ref (r 1), change := .stats ⟨1,0⟩}]}
    let s : State Text := {cards := [card face .graveyard, card elf, card bonus, card forest]}
    let castMethod := CastMethod.fromGraveyard 0 method
    let choices : AnnouncementChoices := {spellTapPayments := [(0,[r 1])], zonePayments := [(0,r 2)]}
    let action := Action.cast (r 0) [] castMethod choices
    let payment : Payment := {spent := [green], taps := [(r 3,green)], spellOrder := [.zone 0,.tap 0,.mana]}
    guard ((play? book s (.act .one action {payment with taps := [(r 1,green)]})).isNone &&
      (play? book s (.act .one action {payment with spellOrder := [.zone 0,.mana]})).isNone)
    let planned ← Play.prepareCast? book s .one (r 0) (method := castMethod) (choices := choices)
    let .act _ _ plan := planned | none
    guard (plan.taps == [(r 3,green)])
    let cast ← play? book s (.act .one action payment)
    let d ← locked cast
    let creature ← cast.board.lookup (r 1)
    let countered ← counterSpell? cast (r 0).next book .ownersHand
    let done ← replay book cast passes
    return d.total.mana == {exact := [green]} && d.tapPayments == [⟨0,[r 1]⟩] &&
      creature.stat? .power == some 2 && creature.card.tapped &&
      [countered,done].all (fun st => st.cards[0]?.any (·.place == .exile))) = some true := by decide +kernel

/-- Tapping is optional. A negative-power creature may be selected but
cannot raise the price. An ineligible live reference cannot pay the cost. -/
theorem harmonize_optional_tap : (do
    let method := GraveyardCast.harmonize {mana.generic := 1}
    let s : State Text := {
      cards := [card (instant [.graveyardCast method]) .graveyard,
      card {grizzlyBears with stats := some ⟨-2,2⟩},
      card grizzlyBears (.battlefield .two) .two], mana := ⟨[.colorless], []⟩}
    let choose := fun assignments => Play.prepareCast? book s .one (r 0) (method := .fromGraveyard 0 method)
      (choices := {spellTapPayments := assignments})
    guard ((choose [(0,[r 1,r 2])]).isNone && (choose [(0,[r 2])]).isNone &&
      (choose [(0,[(r 1).next])]).isNone && (choose [(0,[r 1]),(0,[r 1])]).isNone)
    let plain ← choose [] >>= play? book s
    let paid ← choose [(0,[r 1])] >>= play? book s
    return plain.tapStatus? (r 1) == some false && paid.tapStatus? (r 1) == some true &&
      (locked paid).any (·.total.mana.generic == 1)) = some true := by decide +kernel

theorem tap_choices_round_trip :
    let choices : AnnouncementChoices := {
      spellAdditions := [⟨.teamwork 0, []⟩], spellTapPayments := [(0,[r 1,r 2])]}
    (Lean.fromJson? (Lean.toJson choices)).toOption = some choices := by decide

end Qedh.Tests.SpellTapPayments
