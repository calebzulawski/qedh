import QedhTests.XMage

namespace Qedh.Tests.BaseRules
open Cards

private def r (i : Nat) : Ref := ⟨i, 0⟩
private def fromCatalog (name : String) := (XMage.catalog.find? (·.name == name)).getD forest
private def permanent (face : Face Text) (p := Player.one) : Card Text :=
  {printed := face, owner := p, place := .battlefield p, controlledSinceTurnBegan := some p}

-- CR 704.3/5j. Both keepers are legal even when another SBA will kill the
-- chosen permanent. A stale or omitted keeper cannot discharge this choice.
private def legend : Face Text := { grizzlyBears with supertypes := [.legendary], abilities := [.keyword .indestructible] }
private def legends : State Text where
  cards := [permanent legend, permanent legend, permanent legend .two]
#guard (play? book legends (.stateBased [] [r 0])).any fun s => (s.board.inZone .battlefield).map Object.ref == [r 0, r 2]
#guard (play? book legends (.stateBased [] [r 1])).any fun s => (s.board.inZone .battlefield).map Object.ref == [r 1, r 2]
#guard (play? book legends (.stateBased [])).isNone && (play? book legends (.stateBased [] [⟨0,1⟩])).isNone
#guard (play? book legends (.stateBased [2] [r 1])).isNone
private def dyingLegend := {legends with effects := [{
  layer := .ptSet, timestamp := 1
  selector := .ref (r 0), change := .setStats ⟨1,0⟩}]}
#guard (play? book dyingLegend (.stateBased [1,0] [r 0])).any fun s =>
  (s.board.inZone (.graveyard .one)).map (·.ref.slot) == [1,0]

-- A fixture without a recorded legend choice must pass for either keeper.
private def branching : XMage.Script := {
  source := "adapter regression", start := Lean.toJson legends, beginFirstTurn := true
  steps := [.advance (.quiet ⟨1,.upkeep⟩) .decline true] }
#guard branching.check.toOption.any (fun states => states.length == 2)
#guard !({branching with steps := branching.steps ++ [.expect (.zone (r 0) .battlefield)]} : XMage.Script).check.isOk

-- CR 606, 608 and 404.3. A zero-symbol loyalty activation still uses the
-- permanent's activation for the turn. Mill pauses with the ability on the stack.
private def jace := {permanent (fromCatalog "Jace, Memory Adept") with counters := List.replicate 4 .loyalty}
private def library (f : Face Text) (i : Nat) : Card Text :=
  {printed := f, owner := .two, place := .library, position := i}
private def millStart : State Text := {cards := [jace, library forest 0, library grizzlyBears 1]}
private def mill := Action.activate (r 0) 1 [.player .two]
#guard isLegal book millStart .one mill
#guard !isLegal book {millStart with step := .endStep} .one mill
#guard !isLegal book millStart .one (.activate (r 0) 2 [])
private def milling := replay book millStart [.act .one mill, .act .one .pass, .act .two .pass]
-- A saved mid-resolution position from before the shared resolution prompt
-- gained mana choices still resumes with the same source, order and continuation.
#guard milling.any fun s => Id.run do
  let .ok fields := (Lean.toJson s).getObj? | return false
  let old := Lean.Json.mkObj (("graveyardChoice", Lean.toJson s.graveyardChoice) ::
    fields.toList.filter (fun (k, _) => k != "resolutionPrompt" && k != "playerCounters"))
  return (XMage.decodeState old).toOption == some s

#guard milling.any fun s => Play.decision s == .orderGraveyard .two [r 1,r 2] &&
    s.stack.length == 1 && !isLegal book s .one .pass &&
    (play? book s (.orderGraveyard .one [r 2,r 1])).isNone &&
    (play? book s (.orderGraveyard .two [r 1,r 1])).isNone
#guard (milling.bind (play? book · (.orderGraveyard .two [r 2,r 1]))).any fun s =>
    s.stack.isEmpty && s.window == .priority .one && !isLegal book s .one mill &&
    (s.board.inZone (.graveyard .two)).map (·.ref.slot) == [2,1]
#guard (milling.bind (play? book · (.orderGraveyard .two [r 1,r 2]))).any fun s =>
    (s.board.inZone (.graveyard .two)).map (·.ref.slot) == [1,2]

-- CR 115.3/6. The last loyalty ability can target neither, either, or both
-- players. Repeating one player is illegal for this single target group.
private def ultimate := {millStart with cards := [{jace with counters := List.replicate 7 .loyalty}]}
#guard [[], [.player .two], [.player .two, .player .one]].all fun ts =>
    isLegal book ultimate .one (.activate (r 0) 2 ts)
#guard !isLegal book ultimate .one (.activate (r 0) 2 [.player .two, .player .two])

-- CR 508/510. Damage to an attacked planeswalker removes loyalty. Losing the
-- defender does not redirect damage to the player.
private def attackStart : State Text := {
  cards := [permanent grizzlyBears, {jace with owner := .two, place := .battlefield .two}]
  step := .attackers, window := .turnAction }
private def attackWalker := Action.attackDefenders [⟨r 0, .object (r 1)⟩]
#guard !isLegal book attackStart .one (.attackDefenders [⟨r 0, .object (r 0)⟩])
#guard (play? book attackStart (.act .one attackWalker)).any fun s =>
    let result := Play.advance book s (.atStep ⟨1,.endCombat⟩) .decline
    result.reason == .reached && result.state.life .two == 20 &&
    result.state.cards[1]?.any (fun c => c.counters.count .loyalty == 2)
#guard (play? book attackStart (.act .one attackWalker)).any fun s =>
    let st := s.moveToTop (r 1) .graveyard
    forcedDamage? {st with step := .damage} == some []

-- CR 510.4. Eligibility in the second damage step uses the remembered first
-- step and the current double-strike ability.
private def early : Card Text := { permanent grizzlyBears with printed.abilities := [.keyword .firstStrike] }
private def afterFirst := advanceStep {attackStart with step := .blockers, attackers := [r 0], cards := [early]}
#guard afterFirst.step == .firstDamage && afterFirst.firstStrikers == [r 0]
#guard forcedDamage? (advanceStep {afterFirst with cards := [permanent grizzlyBears]}) == some []
#guard forcedDamage? (advanceStep {afterFirst with cards := [{early with printed.abilities := [.keyword .doubleStrike]}]}) ==
    some [⟨r 0,.player .two,2⟩]

-- CR 111.7–8, 603.10 and 704.5d/q. Leaving tokens trigger before ceasing;
-- references to later slots keep their identity. Opposing counters cancel in a batch.
private def fungus := permanent (fromCatalog "Deathbloom Thallid")
private def lethal : State Text := {cards := [{fungus with damage := 2, kind := .token}, permanent grizzlyBears]}
#guard (play? book lethal (.stateBased [])).any fun s =>
    s.waiting.length == 1 && pending s == [.ceaseToken ⟨0,1⟩] &&
    (s.moveToTop ⟨0,1⟩ (.battlefield .one)) == s
#guard (replay book lethal [.stateBased [], .stateBased [], .stackTriggers .one [.plain 0 []], .act .one .pass, .act .two .pass]).any fun s =>
    (s.board.lookup ⟨0,1⟩).isNone && (s.board.lookup (r 1)).isSome &&
    (s.board.lookup (r 2)).any (fun o => o.card.isToken && o.card.owner == .one)
private def counters : State Text := {cards := [{permanent grizzlyBears with counters := [.plusOne,.plusOne,.minusOne]}]}
#guard (counters.board.lookup (r 0)).bind Object.creatureStats == some ⟨3,3⟩
#guard (play? book counters (.stateBased [])).any fun s => s.cards[0]?.any (·.counters == [.plusOne])

-- The damage source can change controller and leave before its ability
-- resolves. The replacement uses its last controller and the ability keeps
-- its original controller.
private def pinger : Face Text := {grizzlyBears with abilities := [.text (.activated {}
  (AbilityBody.withTarget .player fun p => [.damageTarget p.asDamage 1]))]}
private def lastKnown : State Text := {cards := [permanent pinger, permanent (fromCatalog "Fiery Emancipation") .two]}
#guard (play? book lastKnown (.act .one (.activate (r 0) 0 [.player .one]))).any fun activated =>
    let changed := {activated with effects := [{layer := .control, timestamp := 1, selector := .ref (r 0), change := .setController .two}]}
    let moved := changed.moveToTop (r 0) .graveyard
    moved.stackAbilities.head?.any (fun e => e.ability.controller == .one &&
      e.ability.lastKnownSource.any (·.values.controller == some .two)) &&
    (replay book moved [.act .one .pass, .act .two .pass]).any (fun s => s.life .one == 17)

end Qedh.Tests.BaseRules
