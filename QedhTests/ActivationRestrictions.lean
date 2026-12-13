import Qedh.Game

namespace Qedh.Tests.ActivationRestrictions

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot, generation⟩

private def instant (abilities : List (Ability Unit)) : Face Unit :=
  {name := "Instant", types := [.instant], cost := some {}, abilities}

private def creature (abilities : List (Ability Unit) := []) : Face Unit :=
  {name := "Creature", types := [.creature], stats := some ⟨2, 3⟩, abilities}

private def card (face : Face Unit) (place : Place) (owner := Player.one) : Card Unit :=
  {printed := face, owner, place}

private def tap := Action.tapForMana (r 0) .colorless
private def activate := Action.activate (r 0) 1 []
private def cast := Action.cast (r 1) []
private def special := Action.special (.fromAbility (r 2) 0)
private def passes : List Move := [.act .one .pass, .act .two .pass]

private def responder : Face Unit := creature [.tapForMana .colorless, .text (.activated {} {}), .keyword .haste]

private def responsePosition (locks : List (Ability Unit)) : State Unit :=
  {cards := [card responder (.battlefield .one), card (instant []) .hand,
    card (creature [.text (.specialAction .discardSelf)]) .hand,
    card (instant locks) (.stack .two) .two]}

theorem split_second_locks_responses :
    let plain := responsePosition []
    let locked := responsePosition [.keyword .splitSecond]
    let cleared := locked.moveToTop (r 3) .graveyard
    isLegal .empty plain .one cast && isLegal .empty plain .one activate &&
      !isLegal .empty locked .one cast && !isLegal .empty locked .one activate &&
      isLegal .empty cleared .one cast && isLegal .empty cleared .one activate := by decide

theorem split_second_can_itself_be_cast : (do
    let s := responsePosition []
    let split := s.edit (r 1) fun c => {c with printed := instant [.keyword .splitSecond]}
    let castSpell ← play? .empty split (.act .one cast)
    return castSpell.board.hasSplitSecond && castSpell.stack.head?.any (·.id == .spell (r 1 1))) = some true := by decide

set_option maxRecDepth 4500 in
theorem split_second_allows_mana_special_actions_and_triggers : (do
    let s := responsePosition [.keyword .splitSecond]
    let watch := Ability.text (α := Unit) (.triggered (.tappedForMana .controller .any) {})
    let start := s.edit (r 0) fun c => {c with printed.abilities := c.printed.abilities ++ [watch]}
    let discarded ← play? .empty start (.act .one special)
    guard (discarded.cards[2]?.any (·.place == .graveyard) && discarded.stack.length == 1)
    let funded ← play? .empty discarded (.act .one tap)
    let [ability] := funded.waiting | none
    let stacked ← play? .empty funded (.stackTriggers .one [.plain ability.id []])
    let done ← replay .empty stacked passes
    return done.mana.one == [.colorless] && done.stack.length == 1 && done.board.hasSplitSecond &&
      !isLegal .empty done .one cast) = some true := by decide

theorem split_second_is_redundant :
    let one := responsePosition [.keyword .splitSecond]
    let two := responsePosition [.keyword .splitSecond, .keyword .splitSecond]
    [cast, activate, tap, special].map (isLegal .empty one .one) =
      [cast, activate, tap, special].map (isLegal .empty two .one) := by decide

private def detainment : Ability Unit := .text (.spell
  (AbilityBody.withTarget (.permanent .any) fun target => [.detain (.target target)]))

/-- The controller of the detaining spell fixes the deadline. Changing
control, copying the face or clearing damage at cleanup leaves the deadline intact. -/
theorem detain_restricts_the_live_permanent : (do
    let s : State Unit := {cards := [card responder (.battlefield .one),
      card (creature []) (.battlefield .two) .two, card (instant [detainment]) (.stack .two [.object (r 0)]) .two]}
    guard (canAttack s.board .one (r 0) && isLegal .empty s .one activate && isLegal .empty s .one tap)
    let done ← replay .empty s passes
    let blocking := {done with active := .two, attackers := [r 1]}
    guard (!canAttack done.board .one (r 0) && !canBlock blocking blocking.board ⟨r 0, r 1⟩ &&
      !isLegal .empty done .one activate && !isLegal .empty done .one tap)
    let next := beginTurn done .one 2
    let stolen := next.edit (r 0) fun c => {c with place := .battlefield .two, printed := creature []}
    let expired := beginTurn stolen .two 3
    let blinked := (next.moveToTop (r 0) .exile).moveToTop (r 0 1) (.battlefield .one)
    return next.cards[0]?.any Card.isDetained && stolen.cards[0]?.any Card.isDetained &&
      expired.cards[0]?.any (!·.isDetained) && blinked.cards[0]?.any (!·.isDetained)) = some true := by decide

theorem separate_detention_deadlines :
    let source := (card responder (.battlefield .one)).detain .one |>.detain .two
    let s : State Unit := {cards := [source]}
    let first := enterUntap s .one 2
    let second := enterUntap first .two 3
    (first.cards[0]?.map (·.combatEffects), second.cards[0]?.map (·.combatEffects)) =
      (some [.detainedBy .two], some []) := by decide

theorem activation_prohibition_mana_exception :
    let law := fun all => card (creature [.text (.staticRules {
      prohibitions := [.activate (.ref (r 0)) .opponents all]})]) (.battlefield .two) .two
    let s : State Unit := {cards := [card responder (.battlefield .one), law false]}
    let all := {s with cards := [card responder (.battlefield .one), law true]}
    !isLegal .empty s .one activate && isLegal .empty s .one tap && !isLegal .empty all .one tap &&
      (fundingPermanents ⟨all, all.board, .one⟩ .empty).isEmpty := by decide

end Qedh.Tests.ActivationRestrictions
