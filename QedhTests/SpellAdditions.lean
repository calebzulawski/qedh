import QedhTests.XMage.Snapshot

namespace Qedh.Tests.SpellAdditions
open Cards

private def r (slot : Nat) : Ref := ⟨slot, 0⟩
private def card (face : Face Text) (place : Place := .hand) (owner := Player.one) : Card Text :=
  {printed := face, owner, place}
private def instant (abilities : List AbilityText) : Face Text :=
  {name := "Spell", types := [.instant], cost := some {}, abilities := abilities.map (fun text => .text text)}
private def paid (key : SpellAdditionKey) : SpellAdditionTest := ⟨.specific key, true⟩
private def passes (p := Player.one) : List Move := [.act p .pass, .act p.opponent .pass]
private def whenPaid (key : SpellAdditionKey) : RuleCondition [] :=
  .atLeast (.spellAdditionCount (.specific key)) (.constant 1)
private def markCreature (kind : CounterKind) : AbilityBody :=
  AbilityBody.withTarget (.object (.both (.inZone .battlefield) (.hasType .creature))) fun target =>
    [.putCounters (.target target) kind 1]

/-- Two identical prices have independent links and target occurrences.
The copy inherits both elections and can choose a new target. -/
theorem linked_kickers : (do
    let face := instant [
      .castAddition (.kicker 0 {resources.mana.generic := 1}),
      .castAddition (.kicker 1 {resources.mana.generic := 1}),
      .spellIfPaid (paid (.kicker 0)) (markCreature .plusOne),
      .spellIfPaid (paid (.kicker 1)) (markCreature .shield)]
    let s : State Text := {cards := [card face, card grizzlyBears (.battlefield .one),
      card grizzlyBears (.battlefield .two) .two], mana := ⟨[.colorless, .colorless], []⟩}
    let first := Target.object (r 1)
    let second := Target.object (r 2)
    let choose := fun keys ts =>
      Play.prepareCast? book s .one (r 0) ts (choices := {spellAdditions := keys.map (⟨·, []⟩)})
    guard ((choose [] [first]).isNone && (choose [.kicker 0, .kicker 0] [first]).isNone &&
      (choose [.kicker 2] [first]).isNone && (choose [.kicker 1] []).isNone)
    let onlySecond ← choose [.kicker 1] [first] >>= play? book s
    let resolved ← replay book onlySecond (passes)
    guard ((resolved.cards[1]?).any (fun c => c.counters == [.shield]))
    let both ← choose [.kicker 1, .kicker 0] [first, second] >>= play? book s
    let copy ← copyStackSpell? book both (r 0).next .two (some [second, second])
    let original ← both.cards[0]?.bind Card.declaredCost
    let inherited ← copy.cards[3]?.bind Card.declaredCost
    let result ← replay book copy (passes ++ [.stateBased []] ++ passes)
    return inherited == original && original.total.mana.generic == 2 &&
      (result.cards[1]?).any (fun c => c.counters == [.plusOne]) &&
      (result.cards[2]?).any (fun c => c.counters.count .shield == 2 && c.counters.count .plusOne == 1)) =
    some true := by decide +kernel

/-- CR 601.4. One mode is available without kicker. Kicker lets the caster
choose both while the engine retains printed order for targets and effects. -/
theorem kicker_changes_available_modes : (do
    let modes : ModalAbility := ⟨⟨markCreature .plusOne, none, 1⟩, ⟨markCreature .shield, none, 1⟩, [], .count 1 1, false⟩
    let face := instant [.castAddition (.kicker 0 {resources.mana.generic := 1}),
      .modalSpellIfPaid modes (paid (.kicker 0)) (.count 1 2)]
    let s : State Text := {cards := [card face, card grizzlyBears (.battlefield .one),
      card grizzlyBears (.battlefield .two) .two], mana := ⟨[.colorless], []⟩}
    let targets := [Target.object (r 1), .object (r 2)]
    guard ((Play.prepareCast? book s .one (r 0) targets (modes := [[1,0]])).isNone)
    let move ← Play.prepareCast? book s .one (r 0) targets (modes := [[1,0]])
      (choices := {spellAdditions := [⟨.kicker 0, []⟩]})
    let stack ← play? book s move
    guard ((stack.cards[0]?).any (fun c => c.chosenModes == [[0,1]]))
    let done ← replay book stack (passes)
    return (done.cards[1]?).any (fun c => c.counters == [.plusOne]) &&
      (done.cards[2]?).any (fun c => c.counters == [.shield])) = some true := by decide +kernel

/-- One multikicker price has two independent Phyrexian decisions and the
same X on each payment. Its entry counter replacement sees the payment count,
and a linked intervening-if trigger can inspect it after the spell leaves the stack. -/
theorem multikicker_entry_and_symbols : (do
    let cost : SpellAdditionPrice := {resources.mana.symbols := [.variable, .phyrexian .green]}
    let face : Face Text := {grizzlyBears with cost := some {}, abilities := [
      .text (.castAddition (.kicker 1 cost true)),
      .text (.staticRules {entersWith := [⟨.plusOne, .spellAdditionCount .kicked, .controller⟩]}),
      .text (.triggered .selfEnters {instructions := [.changeLife .controller 3]}
        (whenPaid (.kicker 1))),
      .text (.triggered .selfEnters {} (whenPaid (.kicker 0)))]}
    let s : State Text := {cards := [card face], mana := ⟨[.colorless, .colorless, .colored .green], []⟩}
    let choices : AnnouncementChoices := {
      x := 1
      spellAdditions := [⟨.kicker 1, [.life]⟩, ⟨.kicker 1, []⟩]}
    let cast ← Play.prepareCast? book s .one (r 0) (choices := choices)
    let stack ← play? book s cast
    let before ← stack.cards[0]?.bind Card.declaredCost
    guard (before.total == {mana := {generic := 2, exact := [.colored .green]}, life := 2} && stack.life.one == 18)
    let entered ← replay book stack (passes)
    let p ← entered.board.lookup (r 0).next.next
    let [trigger] := entered.waiting | none
    guard (p.card.counters == [.plusOne, .plusOne] && p.card.declaredCost == some before &&
      (SpellAdditionCount.specific (.kicker 1)).eval p.card.spellAdditions == 2 &&
      ((entered.moveToTop p.ref .exile).cards[0]?).any (fun c => c.spellAdditions.isEmpty))
    let pushed ← play? book entered (.stackTriggers .one [.plain trigger.id []])
    let done ← replay book (pushed.moveToTop p.ref .exile) (passes)
    return done.life.one == 21) = some true := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- Bargain sees the live permanent's types or token status. Only the
bargained spell has the extra target, and the payment keeps its move receipt. -/
theorem bargain_pays_for_conditional_target : (do
    let face := instant [.castAddition (.bargain 0), .spellIfPaid (paid (.bargain 0)) (markCreature .shield)]
    let token := {card grizzlyBears (.battlefield .one) with kind := .token}
    let s : State Text := {cards := [card face, card grizzlyBears (.battlefield .one), token,
      card alphaMyr (.battlefield .two) .two, card alphaMyr (.battlefield .one),
      card {alphaMyr with types := [.enchantment]} (.battlefield .one)]}
    let castWith := fun i ts => Play.prepareCast? book s .one (r 0) ts (choices := {
      spellAdditions := [⟨.bargain 0, []⟩], zonePayments := [(0, r i)]})
    let target := Target.object (r 1)
    guard ((castWith 1 [target]).isNone && (castWith 3 [target]).isNone && (castWith 2 []).isNone &&
      (castWith 4 [target]).isSome && (castWith 5 [target]).isSome)
    let stack ← castWith 2 [target] >>= play? book s
    let d ← stack.cards[0]?.bind Card.declaredCost
    let done ← replay book stack (.stateBased [] :: passes)
    return d.zoneChanges == [⟨0, .sacrifice, r 2, .battlefield, .graveyard .one, none⟩] &&
      (done.cards[1]?).any (fun c => c.counters == [.shield])) = some true := by decide +kernel

/-- Opting into an ordinary optional discard uses the same index list as
resource additions. Its required move is checked before any result commits. -/
theorem optional_move_component : (do
    let face := instant [.staticRules {costRules := [
      {onlySelf := true, change := .additional {life := 1} true},
      {onlySelf := true, change := .additionalZone .discard .any true}]}]
    let s : State Text := {cards := [card face, card forest]}
    let choose := fun opts zones =>
      Play.prepareCast? book s .one (r 0) (choices := {additions := opts, zonePayments := zones})
    guard ((choose [] []).isSome && (choose [] [(0,r 1)]).isNone &&
      (choose [1] []).isNone && (choose [1,1] [(0,r 1)]).isNone)
    let withoutLife ← choose [1] [(0,r 1)] >>= play? book s
    let both ← choose [0,1] [(0,r 1)] >>= play? book s
    let d ← both.cards[0]?.bind Card.declaredCost
    return withoutLife.life.one == 20 && both.life.one == 19 &&
      d.paidAdditional ⟨(r 0).next, 0, 1⟩ &&
      (both.cards[1]?).any (fun c => c.place == .graveyard)) = some true := by decide +kernel

/-- Buyback returns a resolving spell to its owner's hand. Countering it
or losing its only target sends it to the ordinary graveyard. -/
theorem buyback_only_on_resolution : (do
    let face := instant [.castAddition (.buyback 0 {resources.mana.generic := 1}), .spell (markCreature .plusOne)]
    let s : State Text := {
      cards := [card face, card grizzlyBears (.battlefield .one)]
      mana := ⟨[.colorless], []⟩}
    let choose := fun additions => Play.prepareCast? book s .one (r 0) [.object (r 1)]
      (choices := {spellAdditions := additions})
    let plain ← choose [] >>= play? book s
    let bought ← choose [⟨.buyback 0, []⟩] >>= play? book s
    let returned ← replay book bought (passes)
    let ordinary ← replay book plain (passes)
    let failed ← replay book (bought.moveToTop (r 1) .exile) (passes)
    let countered ← counterSpell? bought (r 0).next book
    return (returned.cards[0]?).any (fun c => c.place == .hand && c.spellAdditions.isEmpty) &&
      [ordinary, failed, countered].all (fun st => (st.cards[0]?).any (fun c => c.place == .graveyard))) =
    some true := by decide +kernel

/-- An alternative base price still includes elected additions. The
completed sacrifice supplies a new object for delve in the same payment. -/
theorem bargain_with_alternative_and_delve : (do
    let base := instant [.castAddition (.bargain 0),
      .staticRules {costRules := [{change := .alternative {mana.generic := 1}, onlySelf := true}]}]
    let face := {base with cost := some {generic := 5}, abilities := .keyword .delve :: base.abilities}
    let s : State Text := {cards := [card face, card alphaMyr (.battlefield .one)]}
    let choices : AnnouncementChoices := {
      alternative := some 0, spellAdditions := [⟨.bargain 0, []⟩], zonePayments := [(0, r 1)]}
    let cast ← Play.prepareCast? book s .one (r 0) (choices := choices)
    let next ← play? book s cast
    let spell ← next.board.lookup (r 0).next
    let d ← spell.card.declaredCost
    return spell.manaValue == 5 && d.total.mana.generic == 1 &&
      d.zoneChanges == [⟨0, .sacrifice, r 1, .battlefield, .graveyard .one, none⟩] &&
      d.manaSubstitutions == [⟨.delve (r 1).next, some (r 1).next.next⟩]) = some true := by decide +kernel

theorem spell_additions_round_trip :
    let opts : AnnouncementChoices := {
      spellAdditions := [⟨.bargain 0, []⟩, ⟨.kicker 1, [.life]⟩], zonePayments := [(0, r 2)]}
    (Lean.fromJson? (Lean.toJson opts)).toOption = some opts := by decide

end Qedh.Tests.SpellAdditions
