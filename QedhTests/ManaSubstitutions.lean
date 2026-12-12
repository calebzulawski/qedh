import Qedh.Play
import Qedh.Cards

namespace Qedh.Tests.ManaSubstitutions
open Cards

private def r (slot : Nat) : Ref := ⟨slot, 0⟩
private def green := Mana.colored .green

private def card (face : Face Text) (place : Place := .battlefield .one) (owner := Player.one) : Card Text :=
  {printed := face, place, owner}

private def instant (cost : PrintedManaCost) (keywords : List Keyword) (body : AbilityBody := {}) : Face Text :=
  {name := "Spell", types := [.instant], cost := some cost,
   abilities := keywords.map Ability.keyword ++ [.text (.spell body)]}

private def cast (payment : Payment) := Move.act .one (.cast (r 0) []) payment
private def locked (s : State Text) := (s.cards[0]?).bind Card.declaredCost
private def events (s : State Text) := s.waiting.filterMap fun entry => match entry.origin with
  | .trigger _ event _ => some event
  | _ => none

/-- All three keywords use the same locked mana component. Convoke covers
green with a newly controlled creature, and one colorless unit is spent. -/
theorem mixed_payment : (do
    let mana : Cost := {generic := 2, exact := [green, .colorless]}
    let observer : Face Text := {
      name := "Observer", types := [.enchantment]
      abilities := [.text (.triggered (.taps .any) {})]}
    let s : State Text := {
      mana := ⟨[.colorless], []⟩
      cards := [card (instant mana [.convoke, .improvise, .delve]) .hand,
        card grizzlyBears, card {alphaMyr with types := [.artifact]}, card forest .graveyard, card observer]}
    guard (isLegal book s .one (.cast (r 0) []))
    let move ← Play.prepareCast? book s .one (r 0)
    let next ← play? book s move
    let d ← locked next
    let spell ← next.cards[0]?
    return d.total.mana == mana && d.convoked == [r 1] && d.manaSubstitutions.length == 3 &&
      d.manaSubstitutions.any (fun item => item.choice == .improvise (r 2)) &&
      d.manaSubstitutions.any (fun item => item.choice == .delve (r 3) && item.arrival == some (r 3).next) &&
      spell.manaSpentToCast == [.colorless] && next.mana.one.isEmpty &&
      events next == [.tapped (r 1), .tapped (r 2)]) = some true := by decide +kernel

/-- An artifact creature contributes one unit. Exact colorless remains in
the residual even when either tap keyword can pay the generic obligation. -/
theorem distinct_objects_and_colorless : (do
    let s : State Text := {
      cards := [card (instant {generic := 2, exact := [.colorless]} [.convoke, .convoke, .improvise]) .hand,
        card alphaMyr, card alphaMyr, card grizzlyBears, card alphaMyr (.battlefield .two) .two]
      mana := ⟨[.colorless], []⟩}
    let reject := fun choices mana => (play? book s (cast {substitutions := choices, spent := mana})).isNone
    guard (reject [.convoke (r 1), .improvise (r 1)] [.colorless] &&
      reject [.convoke (r 1), .improvise (r 2), .convoke (r 3)] [] &&
      reject [.convoke (r 1), .improvise (r 4)] [.colorless] &&
      reject [.convoke (r 1) (some .green), .improvise (r 2)] [.colorless])
    let paid ← play? book s (cast {substitutions := [.convoke (r 1), .improvise (r 2)], spent := [.colorless]})
    return (locked paid).any (fun d => d.convoked == [r 1])) = some true := by decide +kernel

/-- Mana activations precede the substitutions. A creature tapped for
mana can help fund the spell, or it can convoke if it remains untapped. -/
theorem mana_window_precedes_convoke : (do
    let elf := {grizzlyBears with abilities := [.tapForMana green, .keyword .haste]}
    let s : State Text := {cards := [card (instant {generic := 1, exact := [green]} [.convoke]) .hand,
      card elf, card grizzlyBears]}
    let taps := [(r 1, green)]
    guard ((play? book s (cast {taps, spent := [green], substitutions := [.convoke (r 1)]})).isNone)
    let paid ← play? book s (cast {taps, spent := [green], substitutions := [.convoke (r 2)]})
    let other ← play? book s (cast {substitutions := [.convoke (r 1), .convoke (r 2) (some .green)]})
    return (locked paid).any (fun d => d.convoked == [r 2]) &&
      (locked other).any (fun d => d.convoked == [r 1, r 2])) = some true := by decide +kernel

/-- The discard can precede the mana component. Delve then uses the new
graveyard incarnation and supplies a separate public payment result. -/
theorem discard_before_delve : (do
    let base := instant {generic := 1} [.delve]
    let add : Ability Text := .text (.staticRules {costRules :=
      [{change := .additionalZone .discard .any, onlySelf := true}]})
    let spell := {base with abilities := add :: base.abilities}
    let s : State Text := {cards := [card spell .hand, card forest .hand]}
    let announce : AnnouncementChoices := {zonePayments := [(0, r 1)]}
    let action := Action.cast (r 0) [] .ordinary announce
    let plan := Payment.mk [] [] [.delve (r 1).next] [.zone 0, .mana]
    guard (isLegal book s .one action &&
      (play? book s (.act .one action {plan with spellOrder := []})).isNone)
    let move ← Play.prepareCast? book s .one (r 0) (choices := announce)
    let paid ← play? book s move
    let d ← locked paid
    let [receipt] := d.manaSubstitutions | none
    return d.zoneChanges.length == 1 && receipt.choice == .delve (r 1).next &&
      receipt.arrival == some (r 1).next.next &&
      (paid.cards[1]?).any (fun c => c.place == .exile)) = some true := by decide +kernel

/-- Casting and copying preserve the difference between the locked price
and the objects used to pay it. Copying introduces no further payment. -/
theorem copy_keeps_convoke_receipts : (do
    let s : State Text := {cards := [card (instant {generic := 1} [.convoke]) .hand, card grizzlyBears]}
    let paid ← play? book s (cast {substitutions := [.convoke (r 1)]})
    let copied ← copyStackSpell? book paid (r 0).next .two
    let original ← locked paid
    let receipt ← (copied.cards[2]?).bind Card.declaredCost
    return receipt == original && receipt.convoked == [r 1] &&
      copied.paymentObjects (r 2) == paid.paymentObjects (r 0).next &&
      copied.waiting == paid.waiting) = some true := by decide +kernel

/-- The casting permission inside a resolving spell uses the same payment
procedure and preserves the parent spell's continuation. -/
theorem cast_from_resolution : (do
    let body := AbilityBody.withTarget (.object (.inZone (.graveyard .one))) fun target =>
      [.offerCastCardCopy .controller target .printed, .changeLife .controller 1]
    let s : State Text := {cards := [card (instant {generic := 1} [.convoke]) .graveyard,
      card (instant {} [] body) (.stack .one [.object (r 0)]), card grizzlyBears]}
    let prompt ← replay book s [.act .one .pass, .act .two .pass]
    let paid ← play? book prompt (.castCardCopy .one (some []) {substitutions := [.convoke (r 2)]})
    let copy ← paid.board.lookup (r 3).next
    return copy.card.declaredCost.any (fun d => d.convoked == [r 2]) &&
      paid.life.one == 21 && paid.stack.map StackObject.id == [.spell (r 3).next]) =
    some true := by decide +kernel

/-- Choosing life for a Phyrexian symbol leaves a life obligation. The
same spell can use convoke when the player chooses the colored mana route. -/
theorem phyrexian_choice_stays_locked : (do
    let s : State Text := {cards := [card (instant {symbols := [.phyrexian .green]} [.convoke]) .hand,
      card grizzlyBears]}
    let choose := fun payment => Action.cast (r 0) [] .ordinary {symbolPayments := [payment]}
    let substitutions := [ManaSubstitution.convoke (r 1) (some .green)]
    guard ((play? book s (.act .one (choose .life) {substitutions})).isNone)
    let paid ← play? book s (.act .one (choose (.mana (.unit green))) {substitutions})
    let life ← play? book s (.act .one (choose .life))
    return paid.life.one == 20 && paid.tapStatus? (r 1) == some true &&
      life.life.one == 18 && life.tapStatus? (r 1) == some false) = some true := by decide +kernel

end Qedh.Tests.ManaSubstitutions
