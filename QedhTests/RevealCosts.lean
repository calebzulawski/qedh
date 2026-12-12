import QedhTests.XMage.Snapshot

namespace Qedh.Tests.RevealCosts

open Cards

set_option maxHeartbeats 1000000

private def r (slot : Nat) : Ref := ⟨slot, 0⟩
private def passes : List Move := [.act .one .pass, .act .two .pass]
private def card (face : Face Text) (place : Place := .hand) (owner : Player := .one) : Card Text :=
  {printed := face, place, owner}

private def charges (changes : List CostAdjustment) : Ability Text :=
  .text (.staticRules {costRules := changes.map fun change => {change, onlySelf := true}})

private def instant (changes : List CostAdjustment) : Face Text :=
  {name := "Test spell", types := [.instant], cost := some {}, abilities := [charges changes]}

private def revealed (s : State Text) (ref : Ref) : Bool :=
  (s.inspectionView? .two ref).isSome

private def spellCost (s : State Text) : Option CostDeclaration :=
  s.cards[0]?.bind Card.declaredCost

private def merfolk : Subtype := .classified .creature "Merfolk"
private def adept : Face Text := {
  name := "Silvergill Adept", types := [.creature], subtypes := [merfolk], stats := some ⟨2, 1⟩,
  cost := some {exact := [.colored .blue], generic := 1},
  abilities := [charges [.revealOrPay (.choose (.subtype merfolk)) {mana.generic := 3}]]}

private def adeptPosition : State Text := {
  cards := [card adept, card {grizzlyBears with subtypes := [merfolk]}, card grizzlyBears,
    card {grizzlyBears with subtypes := [merfolk]} .hand .two],
  mana := ⟨[.colored .blue, .colorless, .colorless, .colorless, .colorless], []⟩}

private def castWith (s : State Text) (choices : AnnouncementChoices) : Option (State Text) := do
  let cast ← Play.prepareCast? book s .one (r 0) (choices := choices)
  play? book s cast

private def paidAdept : Option (State Text) :=
  castWith adeptPosition {additions := [0], revealPayments := [(0, [r 1])]}

set_option maxRecDepth 6500 in
/-- CR 701.20a/c. Silvergill Adept's mandatory price offers two mutually
exclusive payments. The paid card stays in hand and is visible to both players. -/
theorem silvergill_reveal_or_pay : (do
    let tryCards := fun refs => castWith adeptPosition {additions := [0], revealPayments := [(0, refs)]}
    guard ((tryCards []).isNone && (tryCards [r 0]).isNone && (tryCards [r 2]).isNone &&
      (tryCards [r 3]).isNone && (castWith adeptPosition {revealPayments := [(0, [r 1])]}).isNone)
    let shown ← paidAdept
    let cash ← castWith adeptPosition {}
    let shownCost ← spellCost shown
    let cashCost ← spellCost cash
    return shownCost.revealPayments == [⟨0, [r 1]⟩] && shown.mana.one.length == 3 &&
      (shown.cards[1]? == adeptPosition.cards[1]?) && revealed shown (r 1) && !revealed shown (r 2) &&
      cashCost.revealPayments.isEmpty && cash.mana.one.isEmpty && !revealed cash (r 1)) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 701.20a, 707.10. An original spell can resolve or be countered.
A stack copy inherits the payment receipt and has no reveal lifetime of its own. -/
theorem spell_reveal_ends_when_the_original_leaves : (do
    let shown ← paidAdept
    let copied ← copyStackSpell? book shown (r 0).next .one
    let copy ← copied.cards.getLast?
    guard ((copy.declaredCost.map (·.revealPayments)) == some [⟨0, [r 1]⟩] && revealed copied (r 1))
    let countered ← counterSpell? copied (r 0).next book
    let resolved ← replay book shown passes
    return countered.stack.length == 1 && !revealed countered (r 1) &&
      resolved.stack.isEmpty && !revealed resolved (r 1)) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- A chosen spell addition contributes its reveal even when the spell
suspends for a resolution choice. Declining the addition reveals nothing. -/
theorem optional_reveal_stays_visible_during_resolution : (do
    let pending := Ability.text (.spell {instructions := [
      .chooseNumber .controller (.constant 0) (some (.constant 0)) .nothing]})
    let kicker := Ability.text (.castAddition (.kicker 0 {reveals := [.choose .any]}))
    let face := {instant [] with abilities := [pending, kicker]}
    let s : State Text := {cards := [card face, card forest]}
    let plain ← castWith s {}
    let kicked ← castWith s {spellAdditions := [⟨.kicker 0, []⟩], revealPayments := [(0, [r 1])]}
    let waiting ← replay book kicked passes
    guard (waiting.resolutionPrompt.isSome && revealed waiting (r 1))
    let done ← play? book waiting (.chooseNumber .one 0)
    return !revealed plain (r 1) && !revealed done (r 1)) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- A whole-hand alternative chooses every physical card still in the hand
once the spell has moved to the stack, including an empty hand. -/
theorem whole_hand_can_pay_an_alternative_price : (do
    let face := {instant [.alternativeReveal (.choose .any .all)] with cost := some {generic := 6}}
    let s : State Text := {cards := [card face, card forest, card grizzlyBears]}
    let alternate := fun position answers => commitCast book position .one (r 0) [] {}
      (choices := {alternative := some 0, revealPayments := answers})
    guard ((alternate s [(0, [r 1])]).isNone)
    let shown ← alternate s []
    let cost ← spellCost shown
    let empty ← alternate {s with cards := [card face]} []
    let emptyCost ← spellCost empty
    return cost.revealPayments == [⟨0, [r 1, r 2]⟩] && revealed shown (r 1) && revealed shown (r 2) &&
      emptyCost.revealPayments == [⟨0, []⟩]) = some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- CR 601.2h. Returning a creature can provide the card paid to a reveal
component. The legalizer finds the order and the commit path checks it. -/
theorem spell_pays_reveal_against_the_current_board : (do
    let face := instant [.additionalReveal (.choose .any), .additionalMove (.choose (.returnToHand) .any)]
    let s : State Text := {cards := [card face, card grizzlyBears (.battlefield .one)]}
    let choices : AnnouncementChoices := {revealPayments := [(0, [(r 1).next])], zonePayments := [(0, r 1)]}
    let bad := Move.act .one (.cast (r 0) [] .ordinary choices) {spellOrder := [.mana, .reveal 0, .zone 0]}
    guard ((play? book s bad).isNone)
    let good ← Play.prepareCast? book s .one (r 0) (choices := choices)
    let .act _ _ payment := good | none
    let shown ← play? book s good
    let cost ← spellCost shown
    return payment.spellOrder == [.mana, .zone 0, .reveal 0] && revealed shown (r 1).next &&
      cost.revealPayments == [⟨0, [(r 1).next]⟩] && cost.zoneChanges.map (·.object) == [r 1]) =
    some true := by decide +kernel

private def activationPosition : State Text :=
  let cost : ActivationCost := {
    revealCosts := [.choose .any (.count (.exactly 2))], zoneCosts := [.choose .discard .any]}
  let face : Face Text := {name := "Observer", types := [.artifact], abilities := [.text (.activated cost {})]}
  {cards := [card face (.battlefield .one), card forest, card grizzlyBears]}

set_option maxRecDepth 6500 in
/-- CR 602.2b. An activation can reveal two cards before paying a discard
with one of them. The remaining live card keeps its reveal until resolution. -/
theorem activation_reveal_and_discard_are_ordered : (do
    let choices : AnnouncementChoices := {zonePayments := [(0, r 1)], revealPayments := [(0, [r 1, r 2])]}
    let prepare := fun ch => Play.prepareActivation? book activationPosition .one (r 0) 0 (choices := ch)
    guard ((prepare {choices with revealPayments := [(0, [r 1, r 1])]}).isNone &&
      (prepare {choices with activationCostOrder := [.zone 0, .reveal 0]}).isNone)
    let move ← prepare choices
    let paid ← play? book activationPosition move
    let [entry] := paid.stackAbilities | none
    let d ← entry.ability.declaredCost
    let done ← replay book paid passes
    let copied ← copyStackObject? book paid (.ability entry.ability.id) .one
    let countered := counterStackObject book copied (.ability entry.ability.id)
    return d.revealPayments == [⟨0, [r 1, r 2]⟩] && entry.revealedCards == [r 1, r 2] &&
      (paid.board.lookup (r 1).next).any (·.zone == .graveyard .one) && revealed paid (r 2) && !revealed done (r 2) &&
      countered.stack.length == 1 && !revealed countered (r 2)) =
    some true := by decide +kernel

set_option maxRecDepth 6500 in
/-- A paid reveal is an event even for a card already visible. Its trigger
can keep the card visible independently after the activation leaves the stack. -/
theorem paid_reveal_creates_its_own_trigger : (do
    let cost : ActivationCost := {revealCosts := [.source]}
    let watched := Ability.text (.triggered (.reveals .everyone .any) {})
    let ability := AbilityText.scoped (.only [.hand]) (.activated cost {})
    let s : State Text := {cards := [card {grizzlyBears with abilities := [.text ability]},
      card {alphaMyr with abilities := [watched]} (.battlefield .two) .two]}
    let activated ← play? book s (.act .one (.activate (r 0) 0 []))
    let [implicitReveal, explicitReveal] := activated.waiting | none
    let [entry] := activated.stackAbilities | none
    let d ← entry.ability.declaredCost
    let placed ← play? book activated (.stackTriggers .two [.plain implicitReveal.id, .plain explicitReveal.id])
    let countered := counterStackObject book placed (.ability entry.ability.id)
    let oneLeft ← replay book countered passes
    let done ← replay book oneLeft passes
    return implicitReveal.origin.revealedCard? == some (r 0) && explicitReveal.origin.revealedCard? == some (r 0) &&
      d.revealPayments == [⟨0, [r 0]⟩] && revealed countered (r 0) && revealed oneLeft (r 0) && !revealed done (r 0)) =
    some true := by decide +kernel

#guard (do
  let paid ← paidAdept
  let loaded ← (XMage.roundTripState paid).toOption
  return loaded == paid && revealed loaded (r 1)) == some true

end Qedh.Tests.RevealCosts
