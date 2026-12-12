import QedhTests.XMage.Snapshot

namespace Qedh.Tests.ReturnCasting
open Cards

private def r (slot : Nat) : Ref := ⟨slot,0⟩
private def card (f : Face Text) (place : Place := .battlefield .one) (owner := Player.one) : Card Text :=
  {printed := f, place, owner}
private def green := Mana.colored .green
private def passes : List Move := [.act .one .pass, .act .two .pass]
private def returns (slot : Nat) : AnnouncementChoices := {zonePayments := [(0,r slot)]}
private def receipt (s : State Text) (slot : Nat := 0) :=
  (s.cards[slot]?.bind Card.declaredCost).bind fun cost => cost.zoneChanges.head?

/-- The chosen creature may become tapped while producing mana. The
return follows ownership, and entry counters use the creature's old mana
value after the original object has left the battlefield. -/
theorem web_slinging_mana_and_entry : (do
    let price := StackCastAlternative.webSlinging {mana.exact := [green]}
    let spider := {grizzlyBears with abilities := [.stackAlternative price, .text (.staticRules {
      entersWith := [⟨.plusOne, .ifUsedAlternative .webSlinging (.returnedManaValue 0), .controller⟩]})]}
    let source := {grizzlyBears with
      cost := some {generic := 5}
      abilities := [.tapForMana green, .keyword .haste]}
    let s : State Text := {cards := [card spider .hand, card source (.battlefield .one) .two]}
    let method := CastMethod.usingAlternative (.stack 0) price
    let move ← Play.prepareCast? book s .one (r 0) (method := method) (choices := returns 1)
    let .act _ _ plan := move | none
    guard (plan.taps == [(r 1,green)] && plan.spent == [green] &&
      (play? book s (.act .one (.cast (r 0) [] method (returns 1)) {spent := [green]})).isNone)
    let paid ← play? book s move
    let returned ← receipt paid
    guard (returned.destination == .hand .two && returned.identity? .after == none &&
      returned.returned == some ⟨5,none⟩ &&
      ((paid.paymentObjects (r 0).next).lookup (r 1)).any (·.card.tapped))
    let copied ← copyStackSpell? book paid (r 0).next .one
    let both ← replay book copied (passes ++ passes)
    return [r 0,r 2].all (fun ref => both.cards[ref.slot]?.any (fun c =>
      c.place == .battlefield .one && c.counters.count .plusOne == 5))) = some true := by decide +kernel

/-- An instructed cast can use web-slinging and still owes its return payment. -/
theorem web_slinging_during_resolution : (do
    let permission := StackCastAlternative.webSlinging {}
    let spider := {grizzlyBears with abilities := [.stackAlternative permission]}
    let effect : Face Text := {
      name := "Offer", types := [.instant], abilities := [.text (.spell {instructions :=
        [.offerCardPlay .controller (.specific (r 0)) (.cast .front)]})]}
    let s : State Text := {cards := [card spider .exile,card effect (.stack .one),
      {card grizzlyBears with tapped := true}]}
    let offered ← replay book s passes
    let alternative := some (CastAbilityLocation.stack 0, permission)
    let cast := fun choices => Move.castOfferedCard .one (some []) (choices := choices) (alternative := alternative)
    guard (offered.offeredStackAlternatives book .one == [(.stack 0,permission)] &&
      (play? book offered (cast {})).isNone)
    let paid ← play? book offered (cast (returns 2))
    return (receipt paid).any (·.destination == .hand .one) &&
      (paid.cards[0]?).any (·.stackAlternative? == some permission)) = some true := by decide +kernel

private def sneak := StackCastAlternative.sneak {}
private def sneakMethod := CastMethod.usingAlternative (.stack 0) sneak
private def walker : Face Text :=
  {name := "Walker", types := [.planeswalker], startingLoyalty := 4}

private def sneakCombat : State Text :=
  let entrant := {primalClay with abilities := .stackAlternative sneak :: primalClay.abilities}
  let defending := {card walker (.battlefield .two) .two with counters := List.replicate 4 .loyalty}
  {step := .blockers, attackers := [r 1,r 3], attackedPermanents := [⟨r 1,r 2,false⟩],
    blocks := [⟨r 4,r 3⟩],
    cards := [card entrant .hand,card grizzlyBears,defending,card grizzlyBears]}

/-- Sneak uses the active player's priority after the blocker declaration.
A creature that remained blocked after its blocker left cannot pay. -/
theorem sneak_cast_window : (do
    let action := fun i => Action.cast (r 0) [] sneakMethod (returns i)
    let legal := fun s p i => isLegal book s p (action i)
    return legal sneakCombat .one 1 && !legal sneakCombat .one 3 &&
      !legal {sneakCombat with window := .turnAction} .one 1 &&
      !legal {sneakCombat with step := .endCombat} .one 1 &&
      !legal {sneakCombat with window := .priority .two} .two 1 &&
      !legal {sneakCombat with skippedBlockers := true} .one 1) = some true := by decide +kernel

/-- A resulting permanent enters unblocked and preserves the defender
through as-entry choices. If the defender leaves, it still enters tapped. -/
theorem sneak_inherits_defender : (do
    let cast ← play? book sneakCombat (.act .one (.cast (r 0) [] sneakMethod (returns 1)))
    guard ((receipt cast).any (fun paid => paid.returned.any (·.defender == some (.object (r 2)))))
    let enter := fun start => replay book start (passes ++ [.chooseEntryForm .one 0])
    let next ← enter cast
    let missing ← enter (cast.moveToTop (r 2) .exile)
    let ref := (r 0).next.next
    return next.tapStatus? ref == some true && next.blockStatus? ref == some .unblocked &&
      defendingTarget next next.board ref == some (.object (r 2)) && next.attackers == sneakCombat.attackers &&
      next.resolutionPrompt.isNone && missing.tapStatus? ref == some true &&
      !(missing.attackingCreatures.contains ref) && missing.resolutionPrompt.isNone) = some true := by decide +kernel

/-- A permission can open the graveyard only for a particular alternative.
The granted ability follows the selected card to the stack at its own timestamp. -/
theorem granted_sneak_from_graveyard : (do
    let permission := StackCastAlternative.sneak {mana.exact := [.colored .black]}
    let condition := CastCondition.both (.inZone .spell (.ofActor .graveyard)) (.usingAlternative .sneak)
    let enabler : Face Text := {
      name := "Enabler", types := [.enchantment],
      abilities := [.text (.staticRules {castPermissions := [{condition, spending := .anyType}]})]}
    let s : State Text := {
      step := .blockers, attackers := [r 1], mana := ⟨[green],[]⟩
      cards := [card grizzlyBears .graveyard, card grizzlyBears, card enabler]
      effects := [{
        layer := .ability, timestamp := 7, selector := .ref (r 0)
        change := .grantAbilities [.stackAlternative permission]}]}
    let method := CastMethod.usingAlternative (.origin 0) permission .anyType
    let action := Action.cast (r 0) [] method (returns 1)
    guard (!isLegal book s .one (.cast (r 0) []) &&
      !isLegal book {s with cards := s.cards.take 2} .one action &&
      !isLegal book s .one (.cast (r 0) [] (.usingAlternative (.origin 0) permission) (returns 1)))
    let cast ← play? book s (.act .one action {spent := [green]})
    let spell ← cast.board.lookup (r 0).next
    let next ← replay book cast passes
    let entrant ← next.board.lookup (r 0).next.next
    return spell.card.stackCastGrant == some (.alternative permission 7) &&
      spell.values.face.abilities.any (fun a => a.stackAlternative? == some permission) &&
      entrant.card.stackCastGrant.isNone && entrant.card.tapped &&
      defendingTarget next next.board entrant.ref == some (.player .two)) = some true := by decide +kernel

/-- Beam me up uses the graveyard method and rules out a prohibited return.
The alternative can use the printed mana cost and replaces any stack departure. -/
theorem beam_me_up_permission_and_exile : (do
    let permission := GraveyardCast.beamMeUp none
    let face : Face Text := {
      name := "Transport", types := [.sorcery], cost := some {exact := [green]},
      abilities := [.graveyardCast permission, .text (.spell {instructions := [.changeLife .controller 1]})]}
    let anchored := {grizzlyBears with abilities := [.text (.staticRules {prohibitions := [.beamUp .self]})]}
    let s : State Text := {cards := [card face .graveyard, card anchored, card grizzlyBears,
      card grizzlyBears (.battlefield .two) .two], mana := ⟨[green],[]⟩}
    let method := CastMethod.fromGraveyard 0 permission
    let go := fun i => Play.prepareCast? book s .one (r 0) (method := method) (choices := returns i)
    guard ((go 1).isNone && (go 3).isNone &&
      !isLegal book {s with cards := card {face with types := [.creature]} .graveyard :: s.cards.drop 1}
        .one (.cast (r 0) [] method (returns 2)))
    let paid ← go 2 >>= play? book s
    let receipt ← receipt paid
    let returned ← counterSpell? paid (r 0).next book .ownersHand
    let resolved ← replay book paid passes
    return receipt.action == .returnToHand .beamUp && receipt.destination == .hand .one &&
      resolved.life.one == 21 && [returned,resolved].all (fun st => st.cards[0]?.any (·.place == .exile))) =
    some true := by decide +kernel

theorem legacy_cast_grant_decodes :
    let permission := GraveyardCast.flashbackManaCost
    let saved := Lean.toJson (permission, (7 : Nat))
    (Lean.fromJson? saved).toOption = some (StackCastGrant.graveyard permission 7) := by decide

end Qedh.Tests.ReturnCasting
