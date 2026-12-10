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

private def createAttacking (spec : TokenSpec) (recipient : PlayerSelection []) (dest : AttackDestination [])
    (step : TurnStep := .blockers) (others : List (Card Text) := []) : Option (State Text) := do
  let spell : Face Text := {
    name := "Create attackers", types := [.instant], cost := some {},
    abilities := [.text (.spell {instructions := [.createAttackingTokens recipient spec 1 dest true,
      .adjustLife .controller .gain (.constant 1)]})]}
  let s : State Text := {cards := [card spell .one .hand,walker] ++ others, step}
  replay book s ([.act .one (.cast (r 0) [])] ++ passes)

private def sentry : TokenSpec := {stats := some ⟨2,2⟩, keywords := [.defender]}

private def doubledTokenAttack := do
  let twice : Face Text := {name := "Doubler", types := [.enchantment], abilities := [.text (.staticRules {
    tokenReplacements := [{affects := .controller, matching := .any, change := .copies 2}]})]}
  createAttacking sentry .controller .choose .blockers [card twice .one (.battlefield .one)]

/-- A replacement doubles the token. Each gets its own defender, independently
of declaration restrictions. Both assignments commit together before damage. -/
theorem simultaneous_token_attackers : (do
    let s ← doubledTokenAttack
    let menu := Play.Decision.chooseEntryDefender .one [.player .two,.object (r 1)]
    guard (Play.decision s book == menu && s.cards.length == 3 && s.life.one == 20 &&
      (play? book s (.chooseEntryDefender .two (.player .two))).isNone)
    let next ← play? book s (.chooseEntryDefender .one (.object (r 1)))
    guard (Play.decision next book == menu && next.cards.length == 3 && !next.hadAttackers &&
      (play? book next (.chooseEntryDefender .one (.player .one))).isNone)
    let entered ← play? book next (.chooseEntryDefender .one (.player .two))
    guard (entered.attackers.isEmpty && entered.enteredAttackers == [r 3,r 4] && entered.hadAttackers &&
      entered.life.one == 21 && entered.waiting.isEmpty && [r 3,r 4].all (fun ref =>
        !entered.wasBlocked ref && !canAttack entered.board .one ref &&
        (entered.board.lookup ref).any (fun o => o.card.isToken && o.card.tapped)))
    let ready ← replay book entered passes
    let hits ← forcedDamage? ready
    let done ← play? book ready (.act .one (.damage hits))
    return (done.life.two, (done.board.lookup (r 1)).bind (·.counterCharacteristic? .loyalty))) =
    some (18, some 2) := by decide

theorem ineligible_tokens_enter_tapped :
    [({sentry with types := [.artifact]}, PlayerSelection.controller, AttackDestination.choose, TurnStep.attackers),
     ({sentry with types := [.creature,.battle]}, .controller, .choose, .attackers),
     (sentry, .one (.specified .two), .choose, .attackers),
     (sentry, .controller, .permanent (.specific (r 1 1)), .attackers),
     (sentry, .controller, .player (.specified .two), .precombatMain)].all (fun (spec,who,dest,step) =>
      (createAttacking spec who dest step).any fun s => s.life.one == 21 && !s.hadAttackers &&
        s.resolutionPrompt.isNone && (s.cards[2]?).any (fun c => c.isToken && c.tapped)) = true := by decide

/-- A token entering during beginning of combat keeps the blockers and damage
steps even when the active player subsequently declares zero attackers. -/
theorem early_attacking_token_keeps_combat : (do
    let s ← createAttacking sentry .controller (.player (.opponentOf .controller)) .beginCombat
    let blocking ← replay book s (passes ++ [.act .one (.attack [])] ++ passes)
    guard (blocking.step == .blockers && blocking.attackers.isEmpty && blocking.attackingCreatures == [r 2])
    let damage ← replay book blocking ([.act .two (.block [])] ++ passes)
    return (damage.step, forcedDamage? damage)) = some (.damage,some [⟨r 2,.player .two,2⟩]) := by decide

private def assignSpell (ops : List (Instruction [])) : Face Text := {
  name := "Assign an attacker", types := [.instant], cost := some {}, abilities := [.text (.spell {instructions := ops})]}

set_option maxHeartbeats 1200000 in
/-- A blocker declared against an attacker assigned by an effect deals damage to that attacker.
If the attacker leaves and rejoins after declaration, their old block stays ended. This holds
both for an attacker that previously attacked and one that first joined through the effect. -/
theorem block_an_assigned_attacker : [false,true].all (fun declaredFirst => (do
    let spell := assignSpell [.removeFromCombat (.one (.specific (r 0))),
      .assignAttacker (.specific (r 0)) (.player (.specified .two))]
    let s : State Text := {step := .attackers, window := .turnAction, cards := [
      card grizzlyBears .one (.battlefield .one), card grizzlyBears .two (.battlefield .two),
      card grizzlyBears .one (.battlefield .one), card spell .one .hand, card spell .one .hand]}
    let decl := if declaredFirst then [r 0,r 2] else [r 2]
    let blockers ← replay book s ([.act .one (.attack decl), .act .one (.cast (r 3) [])] ++ passes ++ passes)
    let pair : Block := ⟨r 1,r 0⟩
    let blocked ← play? book blockers (.act .two (.block [pair]))
    let damage ← replay book blocked passes
    let hits ← forcedDamage? damage
    guard (blocked.currentBlocks == [pair] && blocked.blockStatus? (r 0) == some .blocked &&
      forcedBlockerDamage? damage damage.board == some [⟨r 1,.object (r 0),2⟩] &&
      hits.contains ⟨r 0,.object (r 1),2⟩)
    let rejoined ← replay book blocked ([.act .one (.cast (r 4) [])] ++ passes)
    return rejoined.blocks == [pair] && rejoined.currentBlocks.isEmpty &&
      rejoined.blockingCreatures == [r 1] && rejoined.blockStatus? (r 0) == some .unblocked
    ) == some true) = true := by decide +kernel

set_option maxHeartbeats 750000 in
/-- A removed attacker rejoins with the same incarnation. Its historical block
and declared defender survive, but neither determines its new combat damage. -/
theorem rejoin_after_removal : (do
    let spell := assignSpell [.removeFromCombat (.one (.specific (r 0))),
      .assignAttacker (.specific (r 0)) .choose, .adjustLife .controller .gain (.constant 1)]
    let attack := Action.attack [r 0]
    let s : State Text := {step := .attackers, window := .turnAction, cards := [
      card grizzlyBears .one (.battlefield .one), card grizzlyBears .two (.battlefield .two), walker,card spell .one .hand]}
    let blocked ← replay book s ([.act .one attack] ++ passes ++ [.act .two (.block [⟨r 1,r 0⟩])])
    let pending ← replay book blocked ([.act .one (.cast (r 3) [])] ++ passes)
    guard (pending.attackingCreatures.isEmpty && pending.life.one == 20 &&
      Play.decision pending book == .chooseEntryDefender .one [.player .two,.object (r 2)] &&
      (play? book pending (.chooseEntryDefender .two (.player .two))).isNone)
    let assigned ← play? book pending (.chooseEntryDefender .one (.object (r 2)))
    guard (assigned.attackHistory == blocked.attackHistory && assigned.hasAttackedPlayer .one .two &&
      !assigned.isAttackingPlayer .one .two && assigned.enteredAttackers.isEmpty &&
      assigned.attackingCreatures == [r 0] && assigned.blocks == blocked.blocks && assigned.currentBlocks.isEmpty &&
      assigned.blockStatus? (r 0) == some .unblocked && assigned.life.one == 21 &&
      (assigned.board.lookup (r 0)).any (·.card.tapped))
    let ready ← replay book assigned passes
    let hits ← forcedDamage? ready
    let done ← play? book ready (.act .one (.damage hits))
    return (hits,done.life.two,(done.board.lookup (r 2)).bind (·.counterCharacteristic? .loyalty))) =
      some ([⟨r 0,.object (r 2),2⟩],20,some 2) := by decide +kernel

/-- The card remains on the battlefield even when an instruction cannot make
it attack. No replacement defender is offered for an invalid specified one. -/
theorem ineligible_assignments : (do
    let spell := assignSpell [.assignAttacker (.specific (r 0)) (.permanent (.specific (r 1 1))),
      .assignAttacker (.specific (r 1)) .choose, .assignAttacker (.specific (r 2)) .choose,
      .adjustLife .controller .gain (.constant 1)]
    let battle := {grizzlyBears with types := [.creature,.battle], subtypes := [.classified .battle "Siege"], startingDefense := 4}
    let s : State Text := {step := .attackers, cards := [card grizzlyBears .one (.battlefield .one),
      walker, {card battle .one (.battlefield .one) with counters := List.replicate 4 .defense, protector := some .two},
      card spell .one .hand]}
    let done ← replay book s ([.act .one (.cast (r 3) [])] ++ passes)
    return (done.attackingCreatures,done.life.one,done.resolutionPrompt.isNone)) = some ([],21,true) := by decide

#guard (do
  let spell := assignSpell [.assignAttacker (.specific (r 0)) .choose]
  let s : State Text := {step := .beginCombat,
                         cards := [card grizzlyBears .one (.battlefield .one), walker, card spell .one .hand]}
  let pending ← replay book s ([.act .one (.cast (r 2) [])] ++ passes)
  let restored ← (XMage.roundTripState pending).toOption
  let answer := Move.chooseEntryDefender .one (.object (r 1))
  let joined ← play? book restored answer
  let saved ← (XMage.roundTripState joined).toOption
  return restored == pending && play? book pending answer == some saved && saved == joined &&
    saved.assignedAttackers == [r 0] && saved.enteredAttackers.isEmpty) == some true

#guard (do
  let s ← doubledTokenAttack
  let second ← play? book s (.chooseEntryDefender .one (.object (r 1)))
  let saved ← (XMage.roundTripState second).toOption
  let move := Move.chooseEntryDefender .one (.player .two)
  return second == saved && (play? book saved move).isSome && play? book saved move == play? book second move) == some true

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

-- Saved card-entry questions used the pre-entry reference before token entry
-- shared their continuation. A saved blocking plan keeps its chosen attacker.
#guard (do
  let prompt ← (← choice).resolutionPrompt
  let .entryDefender options _ (.entry (.card object controller tapped names forms attachment)) := prompt.question | none
  let legacy := Lean.Json.mkObj [("entryDefender", Lean.Json.mkObj [("options", Lean.toJson options),
    ("object", Lean.toJson object), ("controller", Lean.toJson controller), ("tapped", Lean.toJson tapped),
    ("names", Lean.toJson names), ("forms", Lean.toJson forms), ("attachment", Lean.toJson attachment)])]
  let block := EntryBlock.specified (some (r 7))
  let oldPlan := Lean.Json.mkObj [("attachment", Lean.toJson EntryAttachment.choose), ("blocking", Lean.toJson block)]
  let plan ← (Lean.fromJson? (α := TokenEntryPlan) oldPlan).toOption
  return (Lean.fromJson? (α := ResolutionQuestion Text) legacy).toOption == some prompt.question &&
    plan == {combat := .blocking block}) == some true

end Qedh.Tests.AttackingEntry
