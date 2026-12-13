import QedhTests.XMage.Snapshot

namespace Qedh.Tests.CombatRequirements
open Cards

private def r (i : Nat) : Ref := ⟨i,0⟩
private def creature (p : Player) (abilities : List (Ability Text) := []) : Card Text :=
  {printed := {grizzlyBears with abilities}, owner := p, place := .battlefield p, controlledSinceTurnBegan := some p}
private def pos (step : TurnStep) (cards : List (Card Text)) : State Text :=
  {cards, step, window := .turnAction}
private def walker : Card Text :=
  {printed := {name := "Walker", types := [.planeswalker], startingLoyalty := 4}, owner := .two,
   place := .battlefield .two, counters := List.replicate 4 .loyalty}
private def mandatory := Ability.combatRequirement (α := Text) (.attack .thisObject)

theorem attacker_eligibility_and_tap : (do
    let pair := Ability.combatRestriction (α := Text) (.minimumAttackers 2)
    let a := creature .one [pair]
    let vigilant := creature .one [pair,.keyword .vigilance]
    let battle := {a with printed := {a.printed with types := [.battle,.creature]}, counters := [.defense]}
    let s := pos .attackers [a,vigilant,battle]
    guard (!isLegal book s .one (.attack [r 0]) && !canAttack s.board .one (r 2))
    let next ← play? book s (.act .one (.attack [r 1,r 0]))
    return (next.cards.map (·.tapped), next.attackers, next.stack.isEmpty)) =
    some ([true,false,false],[r 1,r 0],true) := by decide

/-- The ordinary single combat in CR 508.1d's worked example. Only the
required attacker can fill the single available place. -/
theorem single_attacker :
    let s := pos .attackers [creature .one [mandatory], creature .one, creature .two [.combatRestriction (.maximumAttackers 1)]]
    let can := fun rs => (play? book s (.act .one (.attack rs))).isSome
    can [r 0] ∧ !can [r 1] ∧ !can [r 0,r 1] ∧ !can [] := by decide

/-- A creature with no requirement can be necessary to enable another
creature's attack. An empty declaration still records a tapped creature's
requirement. Neither fact changes when an ability is removed afterward. -/
theorem had_to_attack : (do
    let needsCompany : Ability Text := .combatRestriction (.minimumAttackers 2)
    let s := pos .attackers [creature .one [mandatory, needsCompany], creature .one]
    let declared ← play? book s (.act .one (.attack [r 0, r 1]))
    let spent := s.edit (r 0) fun c => {c with tapped := true}
    let empty ← play? book spent (.act .one (.attack []))
    let withoutAbility := declared.edit (r 0) fun c => {c with printed.abilities := []}
    let history ← withoutAbility.attackHistory.head?
    let emptyHistory ← empty.attackHistory.head?
    let nextCombat ← play? book {withoutAbility with toCombatState := {}, window := .turnAction}
      (.act .one (.attack []))
    return history.hadToAttack (r 0) && !history.hadToAttack (r 1) &&
      emptyHistory.attacks.isEmpty && emptyHistory.hadToAttack (r 0) &&
      nextCombat.attackHistory.map (·.hadToAttack (r 0)) == [false, true]) = some true := by decide

/-- CR 509.1c's printed menace example. A creature with no requirement can be
necessary to satisfy another creature's requirement without violating menace. -/
theorem mandatory_block_with_menace :
    let s := {pos .blockers [creature .one [.keyword .menace], creature .two [.combatRequirement (.block .thisObject)], creature .two] with
      attackers := [r 0]}
    let can := fun bs => isLegal book s .two (.block bs)
    can [⟨r 1,r 0⟩,⟨r 2,r 0⟩] ∧ can [⟨r 2,r 0⟩,⟨r 1,r 0⟩] ∧
      !can [] ∧ !can [⟨r 1,r 0⟩] ∧ !can [⟨r 2,r 0⟩] ∧
      isLegal book (s.edit (r 2) fun c => {c with tapped := true}) .two (.block []) := by decide

/-- A lure creates one duty per blocker. Must be blocked creates one duty per
attacker. Equal scores allow choices. Duplicate requirements can break a tie. -/
theorem competing_blocks :
    let lure := Ability.combatRequirement (α := Text) (.block .any .thisObject)
    let must := Ability.combatRequirement (α := Text) (.beBlocked .thisObject)
    let position := fun left right => {pos .blockers [creature .one left, creature .one right, creature .two, creature .two] with
      attackers := [r 0,r 1]}
    let both := [Block.mk (r 2) (r 0),⟨r 3,r 0⟩]
    let splitPairs := [Block.mk (r 2) (r 0),⟨r 3,r 1⟩]
    isLegal book (position [lure] [must]) .two (.block both) ∧
    isLegal book (position [lure] [must]) .two (.block splitPairs) ∧
    !isLegal book (position [lure] [must,must]) .two (.block both) ∧
    isLegal book (position [lure] [must,must]) .two (.block splitPairs) ∧
    !isLegal book (position [must] [must]) .two (.block both) := by decide

private def spell (ops : TargetRef [.permanent (.hasType .creature)] .object →
    List (Instruction [.permanent (.hasType .creature)])) : Card Text :=
  {printed := {
     name := "Combat order", types := [.instant], cost := some {},
     abilities := [.text (.spell (AbilityBody.withTarget (.permanent (.hasType .creature)) ops))]},
   owner := .two, place := .hand}

private def resolve (card : Card Text) := do
  let s : State Text := {cards := [creature .one, walker, card], step := .beginCombat, window := .priority .two}
  replay book s [.act .two (.cast (r 2) [.object (r 0)]),.act .two .pass,.act .one .pass,.act .one .pass,.act .two .pass]

/-- A spell requiring the targeted creature to attack its caster survives the
spell's departure and loss of abilities. The opposing walker is a legal
defender again once the instruction's turn expires. -/
theorem specific_defender : (do
    let s ← resolve (spell fun t => [.requireCombatThisTurn (.target t) (.attack .thisObject (.player .controller))])
    let blank := {s with effects := [{layer := .ability, timestamp := 1, change := .setAbilities []}]}
    let attack := fun (st : State Text) dest => isLegal book st .one (.attackDefenders [⟨r 0,dest⟩])
    let next := finishCleanup blank book
    let later := {blank with cards := next.cards}
    return s.step == .attackers && attack blank (.player .two) && !attack blank (.object (r 1)) &&
      !isLegal book blank .one (.attack []) && attack later (.object (r 1)) &&
      (next.cards[0]?).any (·.combatEffects.isEmpty)) = some true := by decide

private def goadedPosition := resolve (spell fun t => [.goad (.target t), .goad (.target t)])

/-- The goader's identity determines the preferred player. An opponent's goad
in a duel can leave a real choice between attacking that player and a
planeswalker. Adding the active player's goad makes the player strictly better. -/
theorem goad_destinations : (do
    let s ← goadedPosition
    let actions := fun (st : State Text) => (isLegal book st .one (.attack []),
      isLegal book st .one (.attack [r 0]),isLegal book st .one (.attackDefenders [⟨r 0,.object (r 1)⟩]))
    let both := s.edit (r 0) (·.goad .one)
    let cleaned := enterUntap both .one 3
    let expired := enterUntap cleaned .two 4
    let read := fun (st : State Text) => st.cards[0]?.map (·.combatEffects)
    return actions s == (false,true,true) && actions both == (false,true,false) &&
      read s == some [.goadedBy .two] && read cleaned == some [.goadedBy .two] && read expired == some []) =
    some true := by decide

theorem goad_copy_and_zone_change : (do
    let s ← goadedPosition
    let blank := {s with effects := [{layer := .ability, timestamp := 1, change := .setAbilities []}]}
    let copy := createTokenCopies book blank [.one] (r 0) 1
    let old ← copy.board.lookup (r 0)
    let token ← copy.board.lookup (r 3)
    let bounced := copy.moveToTop (r 0) .hand
    let next ← bounced.board.lookup (r 0).next
    return (ObjectFilter.goaded.matches copy.board old, ObjectFilter.goaded.matches copy.board token,
      old.values.face == token.values.face, next.card.combatEffects.isEmpty)) = some (true,false,true,true) := by decide

#guard (do
  let s ← goadedPosition
  let loaded ← (XMage.roundTripState s).toOption
  return loaded == s && (Play.advance book loaded (.afterStep ⟨1,.attackers⟩) .decline).reason ==
    .needsChoice (.attackers .one)) == some true

end Qedh.Tests.CombatRequirements
