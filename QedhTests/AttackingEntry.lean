import QedhTests.XMage.Snapshot

namespace Qedh.Tests.AttackingEntry
open Cards

private def r (i : Nat) (generation := 0) : Ref := ⟨i, generation⟩
private def card (f : Face Text) (p : Player) (place : Place) : Card Text :=
  {printed := f, owner := p, place, controlledSinceTurnBegan := some p}
private def walker : Card Text :=
  {printed := {name := "Walker", types := [.planeswalker], startingLoyalty := 4, abilities := [.keyword .hexproof]},
   owner := .two, place := .battlefield .two, counters := List.replicate 4 .loyalty}
private def pos : State Text :=
  {cards := [card yoreTillerNephilim .one (.battlefield .one), card yoreTillerNephilim .one .graveyard,
    walker, card grizzlyBears .two .graveyard], step := .attackers, window := .turnAction}
private def passes : List Move := [.act .one .pass, .act .two .pass]
private def declared := play? book pos (.act .one (.attack [r 0]))
private def choice := do
  let s ← declared
  let [trigger] := s.waiting | none
  guard (s.priorityHolder? book == none && s.attacksAlone (r 0))
  let stack := fun target => Move.stackTriggers .one [.plain trigger.id [.object target]]
  guard ((play? book s (stack (r 3))).isNone)
  replay book s ([stack (r 1)] ++ passes)

/-- The real card uses the ordinary declare, target, resolve, choose and damage
moves. The second Nephilim joins combat with a new reference. Its own identical
attack trigger never fires. Hexproof does not restrict the choice of defender. -/
theorem yore_tiller : (do
    let s ← choice
    guard (s.cards[1]?.any (·.place == .graveyard) && s.attackingCreatures == [r 0] &&
      Play.decision s book == .chooseEntryDefender .one [.player .two, .object (r 2)] &&
      (play? book s (.chooseEntryDefender .two (.player .two))).isNone &&
      (play? book s (.chooseEntryDefender .one (.object (r 0)))).isNone)
    let next ← play? book s (.chooseEntryDefender .one (.object (r 2)))
    guard (next.cards[1]?.any (·.tapped) && next.attackingCreatures == [r 0, r 1 1] &&
      next.attacksAlone (r 0) && !next.isAttackingAlone (r 0) && next.waiting.isEmpty &&
      next.stack.isEmpty && next.priorityHolder? book == some .one)
    let ready ← replay book next (passes ++ [.act .two (.block [])] ++ passes)
    let hits ← forcedDamage? ready
    guard (hits == [⟨r 0, .player .two, 2⟩, ⟨r 1 1, .object (r 2), 2⟩])
    let done ← play? book ready (.act .one (.damage hits))
    return (done.life.two, (done.board.lookup (r 2)).bind (·.counterCharacteristic? .loyalty))) = some (18, some 2) := by decide

private def enter (f : Face Text) (step : TurnStep) (controller : Player) (destination : AttackDestination []) : Option (State Text) := do
  let spell : Face Text := {
    name := "Enter attacking", types := [.instant], cost := some {}
    abilities := [.text (.spell {instructions := [.putAttacking (.specific (r 1)) (.specified controller) destination,
      .adjustLife .controller .gain (.constant 1)]})]}
  let s : State Text := {cards := [card spell .one .hand, card f .one .graveyard, walker], step}
  replay book s ([.act .one (.cast (r 0) [])] ++ passes)

/-- Entering attacking works without haste and ignores defender. An entrant
before declarations survives the empty declaration and keeps the normal combat
steps. An entrant after blocks is unblocked and assigns damage normally. -/
theorem before_and_after_declarations : (do
    let creature := {grizzlyBears with abilities := [.keyword .defender]}
    let early ← enter creature .beginCombat .one (.player (.specified .two))
    guard (early.isAttackingAlone (r 1 1) && !early.attacksAlone (r 1 1) && !canAttack early.board .one (r 1 1))
    let blocking ← replay book early (passes ++ [.act .one (.attack [])] ++ passes)
    guard (blocking.step == .blockers && blocking.enteredAttackers == [r 1 1])
    let late ← enter creature .blockers .one (.player (.specified .two))
    let damage ← replay book late passes
    return (damage.wasBlocked (r 1 1), forcedDamage? damage)) = some (false, some [⟨r 1 1, .player .two, 2⟩]) := by decide

/-- A form and a defender are independent as-entry choices. Each is made
while resolution is suspended. The instruction following entry runs once. -/
theorem form_then_defender : (do
    let first ← enter primalClay .attackers .one .choose
    let .chooseEntryForm .one options := Play.decision first book | none
    guard (options.length == 3 && first.life.one == 20)
    let second ← play? book first (.chooseEntryForm .one 1)
    guard (Play.decision second book == .chooseEntryDefender .one [.player .two, .object (r 2)] &&
      second.life.one == 20 && second.cards[1]?.any (·.place == .graveyard))
    let done ← play? book second (.chooseEntryDefender .one (.player .two))
    let o ← done.board.lookup (r 1 1)
    return (o.values.face.keywords.contains .flying && done.isAttackingAlone o.ref && done.stack.isEmpty,
      done.life.one)) = some (true,21) := by decide

/-- Invalid combat instructions still put the permanent onto the battlefield.
An invalid specified defender never opens a replacement choice. -/
theorem entry_without_participation :
    [(forest, .attackers, .one, .choose),
     ({grizzlyBears with types := [.creature,.battle]}, .attackers, .one, .choose),
     (grizzlyBears, .attackers, .two, .choose),
     (grizzlyBears, .precombatMain, .one, .choose),
     (grizzlyBears, .attackers, .one, .permanent (.specific (r 2 1))),
     (grizzlyBears, .attackers, .one, .permanent (.specific (r 0 0)))].all
      (fun (f,step,p,dest) => (enter f step p dest).any fun s =>
        s.cards[1]?.any (·.place == .battlefield p) && !s.hadAttackers && s.resolutionPrompt.isNone && s.life.one == 21) = true := by decide

/-- Simultaneously declaring three creatures can produce three per-creature
occurrences, two attacked defenders, or one occurrence for the attacking player.
“Attacks alone” always counts the complete declaration before filtering. -/
theorem trigger_cardinalities : (do
    let s : State Text := {cards := [card grizzlyBears .one (.battlefield .one),card grizzlyBears .one (.battlefield .one),
      walker,card forest .one (.battlefield .one),card grizzlyBears .one (.battlefield .one)]}
    let observer ← s.board.lookup (r 0)
    let declarations : List Attack := [⟨r 0,.player .two⟩,⟨r 1,.object (r 2)⟩,⟨r 4,.player .two⟩]
    let events := fun (q : AttackTrigger) => q.events s.board observer .one declarations
    guard ((events {}).length == 3 && (events {grouping := .perDefender}).length == 2 &&
      (events {grouping := .together}).length == 1)
    guard (events {defender := .player .opponents, grouping := .together} ==
      [.attackersDeclared .one [⟨r 0,.player .two⟩,⟨r 4,.player .two⟩]])
    return (events {creature := .thisObject, alone := true}).isEmpty &&
      (events {player := .opponents}).isEmpty) = some true := by decide

/-- A later characteristic, control, or step event cannot create an attack trigger. -/
theorem attacks_only_on_declaration (pattern : AttackTrigger) (board : Board α) (observer : Object α)
    (event : GameEvent) :
    (Trigger.attacks pattern).occurrences board observer event =
      match event with
      | .attackersDeclared player declarations => pattern.events board observer player declarations
      | _ => [] := by
  cases event <;> try rfl
  case sacrificed _ _ destination _ => cases destination <;> rfl

-- Save before the defender choice and resume on either side of the same decision.
#guard (do
  let s ← choice
  let loaded ← (XMage.roundTripState s).toOption
  let move := Move.chooseEntryDefender .one (.player .two)
  return s == loaded && (play? book s move).isSome && play? book loaded move == play? book s move) == some true

end Qedh.Tests.AttackingEntry
