import Qedh

namespace Qedh.Tests.Abilities

example [DecidableEq α] : DecidableEq (Ability α) := inferInstance
example [DecidableEq α] : DecidableEq (StackObject α) := inferInstance
example [DecidableEq α] : DecidableEq (AbilityInstance α) := inferInstance

private inductive Key | pump deriving DecidableEq, Repr

private def changeStats (delta : Stats) : AbilityBody where
  targetSlots := [Cards.creatureSlot]
  instructions := [.modifyTargetUntilEndOfTurn (.atIndex 0) delta]

private def green := Mana.colored .green
private def pumpCost : ActivationCost := { mana.exact := [green], tapSource := true }

private def book : Rulebook Key where
  entries := [(.pump, .activated pumpCost (changeStats ⟨1, 1⟩))]
  unique := by decide

private def creature (abilities : List (Ability Key) := []) : Face Key :=
  { name := "Creature", types := [.creature], cost := some {}, stats := some ⟨2, 2⟩, abilities }

private def permanent (face : Face Key) (p := Player.one) : Card Key :=
  { printed := face, place := .battlefield p, owner := p, controlledSinceTurnBegan := some p }

private def source := permanent (creature [.tapForMana green, .named .pump])
private def recipient := permanent (creature []) .two
private def land : Card Key := permanent { name := "Test land", types := [.land], subtypes := [.forest] }
private def response : Card Key :=
  { printed := { name := "Test response", types := [.instant], cost := some {},
                 abilities := [.text (.spell (changeStats ⟨-2, -2⟩))] }, place := .hand, owner := .two }

private def start : State Key := { cards := [source, recipient, land, response] }
private def src : Ref := ⟨0, 0⟩
private def dst : Ref := ⟨1, 0⟩
private def activate := Action.activate src 1 [.object dst]
private def pay : Payment := { taps := [(⟨2, 0⟩, green)], spent := [green] }

example : Legal book start .one activate := by decide
example : ¬ Legal book { start with window := .priority .two } .two activate := by decide
example : ¬ Legal book start .one (.activate src 0 []) := by decide
example : ¬ Legal book start .one (.activate src 2 [.object dst]) := by decide
example : ¬ Legal book start .one (.activate src 1 [.player .two]) := by decide
example : ¬ Legal book { start with cards := [{ source with controlledSinceTurnBegan := none }, recipient, land] }
    .one activate := by decide
example : ¬ Legal book { start with cards := [{ source with tapped := true }, recipient, land] }
    .one activate := by decide
-- A tap cost reserves this permanent even though it also has a mana ability.
example : ¬ Legal book { start with cards := [source, recipient] } .one activate := by decide
example : (play? book start (.act .one activate { taps := [(src, green)], spent := [green] })).isNone := by decide

private def captured : AbilityInstance Key where
  id := 0
  source := src
  index := 1
  key := some .pump
  controller := .one
  origin := .activation pumpCost
  declaredCost := some {
    base := some {mana := pumpCost.mana.toCost}, adjustments := [], choices := {}
    total := {mana := pumpCost.mana.toCost}}
  program := .fixed (changeStats ⟨1, 1⟩)

private def announced : State Key :=
  { start with
    cards := [{ source with tapped := true }, recipient, { land with tapped := true }, response]
    stackAbilities := [⟨captured, [.object dst], 0, []⟩]
    turnActivity := {activationSources := [src, ⟨2, 0⟩]}
    nextAbilityId := 1 }

example : Transitions book start (.act .one activate pay) announced := by decide
example : announced.stack = [.ability ⟨captured, [.object dst], 0, []⟩] := by decide
example : ¬ MainTiming ⟨announced, announced.board, .one⟩ := by decide

private def responseMoves : List Move :=
  [.act .one .pass, .act .two (.cast ⟨3, 0⟩ [.object src])]
example : (replay book announced responseMoves).map (fun s => s.stack.map StackObject.id) =
    some [.spell ⟨3, 1⟩, .ability 0] := by decide

-- The response kills the source. The same captured activation remains on the
-- stack, resolves, and boosts its original target under its original controller.
private def killSource := responseMoves ++ [.act .two .pass, .act .one .pass, .stateBased [0]]
private def passes : List Move := [.act .one .pass, .act .two .pass]
private def capturedAfterDeparture : AbilityInstance Key :=
  let departed := (announced.board.lookup src).toList.map fun o =>
    {o with values.face.stats := some ⟨0,0⟩, basePT := some ⟨2,2⟩}
  {captured with lastKnown := departed}

theorem activation_survives_source_removal : (replay book announced killSource).map (fun s => (s.stack, s.cards[0]?.map Card.place)) =
    some ([.ability ⟨capturedAfterDeparture, [.object dst], 1, []⟩], some .graveyard) := by decide +kernel
example : (replay book announced (killSource ++ passes)).map (fun s =>
    (s.stack, (s.board.lookup dst).bind Object.creatureStats)) = some ([], some ⟨3, 3⟩) := by decide +kernel

example : (replay book announced (killSource ++ passes)).map (fun s =>
    s.effects.filterMap fun e => e.resolvedFrom.bind fun
      | .ability a => some (a.ability, a.targets)
      | .spell .. => none) = some [(capturedAfterDeparture, [.object dst])] := by decide +kernel

-- A layer can grant a new inline ability. Even identical activations of the
-- same occurrence are distinct stack objects.
private def free : Ability Key := .text (.activated {} {})
private def granted : State Key := { start with effects := [
  { layer := .ability, timestamp := 1, selector := .ref src, change := .setAbilities [free] }] }
private def useFree : Move := .act .one (.activate src 0 [])
example : (replay book granted [useFree, useFree]).map (fun s => s.stack.map StackObject.id) =
    some [.ability 1, .ability 0] := by decide

-- A zero-toughness permanent triggers twice on its own entry. A second
-- player's permanent also sees it enter. Casting the creature requires no targets.
private def boost (n : Int) := changeStats ⟨n, n⟩
private def doomed : Card Key :=
  { printed := { creature [.text (.triggered .selfEnters (boost 1)), .text (.triggered .selfEnters (boost 2))] with
                   stats := some ⟨0, 0⟩ }, owner := .one, place := .hand }
private def whenCreature := Trigger.enters (.hasType .creature)
private def watcher := permanent (creature [.text (.triggered whenCreature (boost 3))]) .two
private def beforeEntry : State Key := { cards := [doomed, watcher] }

private def takeMove (s : State Key) (m : Move) (h : (play? book s m).isSome := by decide) : State Key :=
  (play? book s m).get h

private def cast := takeMove beforeEntry (.act .one (.cast src []))
private def entered := takeMove (takeMove cast (.act .one .pass)) (.act .two .pass)
private def oldSource : Ref := ⟨0, 2⟩
example : entered.effects = [] := by decide
example : entered.waiting.map (fun a => (a.id, a.controller, a.source, a.index, a.origin)) =
    [(0, .one, oldSource, 0, .trigger .selfEnters (.enteredBattlefield oldSource)),
     (1, .one, oldSource, 1, .trigger .selfEnters (.enteredBattlefield oldSource)),
     (2, .two, dst, 0, .trigger whenCreature (.enteredBattlefield oldSource))] := by decide

private def choose (id : Nat) : TriggerChoice := .plain id [.object dst]
private def activeGroup : Move := .stackTriggers .one [choose 1, choose 0]
private def otherGroup : Move := .stackTriggers .two [choose 2]

example : (play? book entered activeGroup).isNone := by decide
private def afterDeath := takeMove entered (.stateBased [0])
example : ¬ Legal book afterDeath .one .pass := by decide +kernel
example : (play? book afterDeath otherGroup).isNone := by decide +kernel
example : (play? book afterDeath (.stackTriggers .one [choose 0])).isNone := by decide +kernel
example : (play? book afterDeath (.stackTriggers .one [choose 0, choose 0])).isNone := by decide +kernel
example : (play? book afterDeath (.stackTriggers .one [choose 0, .plain 1 []])).isNone := by decide +kernel

private def stacked := takeMove (takeMove afterDeath activeGroup (by decide +kernel)) otherGroup (by decide +kernel)
example : stacked.stack.map StackObject.id = [.ability 2, .ability 0, .ability 1] := by decide +kernel
example : stacked.stack.map (StackObject.bodies book) = [[boost 3], [boost 1], [boost 2]] := by decide +kernel
example : stacked.waiting = [] ∧ (stacked.board.lookup oldSource).isNone := by decide +kernel
example : (replay book stacked (passes ++ passes ++ passes)).map (fun s =>
    (s.stack, (s.board.lookup dst).bind Object.creatureStats)) = some ([], some ⟨8, 8⟩) := by decide +kernel

-- An instant can also respond above these triggers. Its only target dies before
-- the remaining abilities resolve, so each leaves the stack without applying a boost.
private def withResponse := { beforeEntry with cards := beforeEntry.cards ++ [response] }
private def triggerResponse : List Move :=
  [.act .one (.cast src []), .act .one .pass, .act .two .pass, .stateBased [0],
   activeGroup, otherGroup, .act .one .pass, .act .two (.cast ⟨2, 0⟩ [.object dst])]
example : (replay book withResponse triggerResponse).map (fun s => s.stack.map StackObject.id) =
    some [.spell ⟨2, 1⟩, .ability 2, .ability 0, .ability 1] := by decide +kernel
set_option maxHeartbeats 2000000 in
example : (replay book withResponse (triggerResponse ++
    [.act .two .pass, .act .one .pass, .stateBased [1]] ++ passes ++ passes ++ passes)).map
    (fun s => (s.stack, s.effects.map Effect.change)) =
    some ([], [.addStats ⟨-2, -2⟩]) := by decide +kernel

-- Sole target disappears with the source. At the priority checkpoint, a trigger
-- with no possible target is removed, and its instructions never run.
private def alone := { beforeEntry with cards := [doomed] }
private def noTargets : List Move :=
  [.act .one (.cast src []), .act .one .pass, .act .two .pass, .stateBased [0],
   .stackTriggers .one [.plain 1 [], .plain 0 []]]
example : (replay book alone noTargets).map (fun s => (s.waiting, s.stack, s.effects)) =
    some ([], [], []) := by decide +kernel

-- Playing a land uses the same entry event as resolving a permanent spell.
private def landWatcher := permanent (creature [.text (.triggered (.enters (.hasType .land)) {})]) .two
example : (play? book { cards := [{ land with place := .hand }, landWatcher] } (.act .one (.playLand src))).map
    (fun s => s.waiting.map AbilityInstance.origin) =
    some [.trigger (.enters (.hasType .land)) (.enteredBattlefield ⟨0, 1⟩)] := by decide

private def stackTarget : Card Key :=
  { response with printed.abilities := [.text (.spell { targetSlots := [.object (.inZone .stack)] })] }
private def responding : State Key where
  cards := [stackTarget, { doomed with place := .stack .one }]
  window := .priority .two
example : Legal book responding .two (.cast src [.object dst]) := by decide
example : ¬ Legal book responding .two (.cast src [.object ⟨0, 1⟩]) := by decide

-- Distinct spell abilities number their slots locally. Losing one target does
-- not shift the others or prevent instructions for a legal target from running.
private def twoSlots : AbilityBody :=
  { targetSlots := [Cards.creatureSlot, Cards.creatureSlot]
    instructions := [.modifyTargetUntilEndOfTurn (.atIndex 0) ⟨1, 1⟩, .modifyTargetUntilEndOfTurn (.atIndex 1) ⟨2, 2⟩] }
private def manyTargets : Card Key :=
  { printed := { name := "Many targets", types := [.instant], cost := some {},
                 abilities := [.text (.spell twoSlots), .text (.spell (boost 4))] }, place := .hand, owner := .one }
private def multiple : State Key := { cards := [source, recipient, response, manyTargets] }
private def invalidateFirst : List Move :=
  [.act .one (.cast ⟨3, 0⟩ [.object src, .object dst, .object dst]), .act .one .pass,
   .act .two (.cast ⟨2, 0⟩ [.object src]), .act .two .pass, .act .one .pass, .stateBased [0]]
example : (replay book multiple (invalidateFirst ++ passes)).map (fun s =>
    (s.stack, (s.board.lookup dst).bind Object.creatureStats)) = some ([], some ⟨8, 8⟩) := by decide +kernel

end Qedh.Tests.Abilities
