import QedhTests.XMage.Snapshot

namespace Qedh.Tests.CombatParticipation
open Cards

private def ref (slot : Nat) : Ref := ⟨slot, 0⟩
private def bear (p : Player) : Card Text :=
  {printed := grizzlyBears, owner := p, place := .battlefield p, controlledSinceTurnBegan := some p}
private def instant (body : AbilityBody) : Card Text :=
  {printed := {name := "Combat test", types := [.instant], cost := some {}, abilities := [.text (.spell body)]},
   owner := .one, place := .hand}

private def typeChange := AbilityBody.withTarget (.permanent (.hasType .creature)) fun t => [
  .untilEndOfTurn (.target t) (.typeLine [.removeTypes [.creature]]),
  .untilEndOfTurn (.target t) (.typeLine [.addTypes [.creature]])]

private def removeCreature := AbilityBody.withTarget (.permanent (.hasType .creature)) fun t =>
  [.removeFromCombat (.target t)]

private def combat (spell : AbilityBody) : State Text :=
  {cards := [bear .one, bear .two, instant spell], step := .attackers, window := .turnAction}

private def passes : List Move := [.act .one .pass, .act .two .pass]
private def attack : Move := .act .one (.attack [ref 0])
private def block : Move := .act .two (.block [⟨ref 1, ref 0⟩])
private def castOn (i : Nat) : Move := .act .one (.cast (ref 2) [.object (ref i)])

/-- A single spell removes and restores the creature type. The restored creature
is on the battlefield but cannot be blocked or assign damage. Declaring it still
causes the blockers and damage steps to take place. -/
theorem restored_attacker : (do
    let ready ← replay book (combat typeChange) ([attack, castOn 0] ++ passes ++ passes)
    guard (ready.step == .blockers && ready.attackers == [ref 0] && ready.attackingCreatures.isEmpty &&
      (combatant ready.board .one (ref 0)).isSome && (play? book ready block).isNone)
    let damage ← replay book ready ([.act .two (.block [])] ++ passes)
    guard (damage.step == .damage && forcedDamage? damage == some [] &&
      !isLegal book damage .one (.damage [⟨ref 0, .player .two, 2⟩]))
    let done ← play? book damage (.act .one (.damage []))
    return done.life.two) = some 20 := by decide +kernel

/-- Removing the last blocker preserves the attacker's blocked status. Trample
then changes who can receive its damage. Neither creature damages the other. -/
private def afterRemovingBlocker (trample : Bool) : Option (Bool × List Hit × Int) := do
  let initial := combat removeCreature
  let cards := initial.cards.modify 0 fun c => if trample then {c with printed.abilities := [.keyword .trample]} else c
  let damage ← replay book {initial with cards} ([attack] ++ passes ++ [block, castOn 1] ++ passes ++ passes)
  guard (damage.wasBlocked (ref 0) && damage.blockingCreatures.isEmpty && damage.currentBlocks.isEmpty)
  let hits ← forcedDamage? damage
  let assigned ← play? book damage (.act .one (.damage hits))
  guard (assigned.cards.all (·.damage == 0))
  let ended ← replay book assigned passes
  let main ← replay book ended passes
  return (ended.wasBlocked (ref 0) && main.step == .postcombatMain && main.toCombatState == {}, hits, main.life.two)

theorem last_blocker_removed :
    afterRemovingBlocker false = some (true, [], 20) ∧
    afterRemovingBlocker true = some (true, [⟨ref 0, .player .two, 2⟩], 18) := by decide

/-- A blocker with first strike still creates the first damage step if the
attacker leaves. A creature in combat can have no remaining combat opponent. -/
theorem blocker_without_attacker : (do
    let initial := combat removeCreature
    let cards := initial.cards.modify 1 fun c => {c with printed.abilities := [.keyword .firstStrike]}
    let first ← replay book {initial with cards} ([attack] ++ passes ++ [block, castOn 0] ++ passes ++ passes)
    guard (first.step == .firstDamage && first.firstStrikers == [ref 1] && first.blockingCreatures == [ref 1] &&
      first.currentBlocks.isEmpty && forcedDamage? first == some [])
    let normal ← replay book first ([.act .one (.damage [])] ++ passes)
    return (normal.step, forcedDamage? normal, normal.life.two)) = some (.damage, some [], 20) := by decide +kernel

/-- Legality of a declaration is checked when it is made. Untapping the attacker,
tapping the blocker, and granting defender and flying afterward preserve both
participation and the damage assigned to the opponent in combat. -/
theorem later_restrictions : (do
    let declared ← replay book (combat removeCreature) ([attack] ++ passes ++ [block])
    let cards := declared.cards.modify 0 fun c =>
      {c with tapped := false, printed.abilities := [.keyword .defender, .keyword .flying]}
    let cards := cards.modify 1 fun c => {c with tapped := true}
    let changed := declared.observeTransition {declared with cards}
    guard (!canAttack changed.board .one (ref 0) && !canBlock changed changed.board ⟨ref 1,ref 0⟩)
    let damage ← replay book changed passes
    let hits ← forcedDamage? damage
    let dealt ← play? book damage (.act .one (.damage hits))
    return (hits, dealt.cards.map Card.damage)) = some ([⟨ref 0, .object (ref 1), 2⟩], [2,2,0]) := by decide

/-- A creature planeswalker can block while being attacked. Each type loss
ends just the role associated with that type, even after it is regained. -/
theorem defender_and_blocker : (do
    let position := combat typeChange
    let both := fun (ts : List CardType) => position.cards.modify 1 fun c => {c with printed.types := ts}
    let s := {position with
      cards := both [.creature,.planeswalker], attackers := [ref 0]
      attackedPermanents := [⟨ref 0, ref 1, false⟩], blocks := [⟨ref 1, ref 0⟩]}
    let check := fun types =>
      let lost := s.observeTransition {s with cards := both types}
      let again := lost.observeTransition {lost with cards := s.cards}
      (again.blockingCreatures, defendingTarget again again.board (ref 0))
    return (check [.creature], check [.planeswalker], check [])) =
    some (([ref 1], none), ([], some (.object (ref 1))), ([], none)) := by decide

-- A resumed combat preserves the removal. Legacy snapshots start with no recorded removals.
#guard (do
  let s := {combat removeCreature with attackers := [ref 0], removedCreatures := [ref 0]}
  let saved := Lean.toJson s
  let loaded ← (Lean.fromJson? (α := State Text) saved).toOption
  let fields ← saved.getObj?.toOption
  let legacy ← (Lean.fromJson? (α := State Text) (.obj (fields.erase "removedCreatures"))).toOption
  return loaded == s && loaded.attackingCreatures.isEmpty && legacy.attackingCreatures == [ref 0]) == some true

end Qedh.Tests.CombatParticipation
