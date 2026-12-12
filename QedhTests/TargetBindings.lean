import QedhTests.XMage

namespace Qedh.Tests.TargetBindings
open Cards Lean

example (r : TargetRef [] use) : False := by simpa using r.valid

example (r : TargetRef [.player, .anyNumberOfPlayers] .players) : r.index = 1 := by
  obtain ⟨i, ok⟩ := r
  cases i with
  | zero => contradiction
  | succ i => cases i with
    | zero => rfl
    | succ i => simp at ok

private def mixed := AbilityBody.withTargets [.player, .anyNumberOfPlayers, .player] fun first group last =>
  [.changeLife (.target first) 1, .changeLife (.group group) 4, .changeLife (.target last) 16]

private def another := AbilityBody.withTarget .player fun p => [.changeLife (.target p) 64]

private def start (bodies : List AbilityBody) : State Text :=
  let face : Face Text := {
    name := "Target binding witness", types := [.instant], cost := some {}, abilities := bodies.map (.text ∘ .spell) }
  { cards := [{ owner := .one, place := .hand, printed := face }] }

private def cast (s : State Text) (chosen : List Target) :=
  replay book s [.act .one (.cast ⟨0,0⟩ chosen), .act .one .pass, .act .two .pass]

private def life (players : List Player) :=
  (cast (start [mixed, another]) (players.map Target.player)).map State.life

example : (do
    let s ← play? book (start [mixed, another]) (.act .one (.cast ⟨0,0⟩ [.player .one, .player .one, .player .two]))
    (← s.stack.head?).targetGroups book) =
    some [(.player, [.player .one]), (.anyNumberOfPlayers, []), (.player, [.player .one]), (.player, [.player .two])] := by decide

-- The first and last slots have the same recipient. Only the members of
-- the middle group get +4, and the next body starts at its own slot zero.
example : life [.one, .one, .two] = some ⟨37,84⟩ ∧
    life [.one, .two, .one, .two] = some ⟨37,88⟩ ∧
    life [.one, .two, .one, .one, .two] = some ⟨41,88⟩ ∧
    life [.one, .two, .two, .one, .two] = none := by decide

private def pause := AbilityBody.withTargets [.anyNumberOfPlayers, .player] fun group fixed =>
  [.addManaSymbol .controller (some (.hybrid (.generic 2) (.unit (.colored .blue)))),
   .changeLife (.target fixed) 1, .changeLife (.group group) 4]
private def paused := cast (start [pause]) [.player .two, .player .one]

-- Save while the spell is resolving and resume through the public move API.
#guard paused.any fun s => Id.run do
  let some prompt := s.resolutionPrompt | return false
  let expected := [TargetBinding.players [.two], .single (some (.player .one))]
  let saved := (XMage.decodeState (toJson s)).toOption
  return prompt.remaining.map (·.targets.values) == [expected, expected] && saved == some s &&
    (saved.bind (play? book · (.chooseMana .one [.colored .blue]))).any fun t =>
      t.life == ⟨21,24⟩ && t.stack.isEmpty && t.resolutionPrompt.isNone

private def onStack (group : List Player) : State Text :=
  let body := AbilityBody.withTargets [.anyNumberOfPlayers, creatureSlot] fun ps creature =>
    [.changeLife .controller 1, .changeLife (.group ps) 4, .untilEndOfTurn (.target creature) (.stats ⟨1,1⟩)]
  let state := start [body]
  -- The chosen creature has since left the battlefield.
  {state with cards := state.cards.map fun c =>
    {c with place := .stack .one ((group.map Target.player) ++ [.object ⟨1,0⟩])}}

private def finish (s : State Text) := replay book s [.act .one .pass, .act .two .pass]

example : ((finish (onStack [])).map State.life = some (.both 20)) ∧
    ((finish (onStack [.two])).map fun s => (s.life, s.effects)) = some (⟨21,24⟩, []) := by decide

-- A spell that chooses an empty group alone still resolves.
example : (cast (start [AbilityBody.withTarget .anyNumberOfPlayers fun ps =>
    [.changeLife (.group ps) 4, .changeLife .controller 1]]) []).map State.life = some ⟨21,20⟩ := by decide

private def bodyFrom (slots : List TargetSlot) (op : Json) : Option AbilityBody :=
  (fromJson? (json% {targetSlots: $slots, instructions: [$op]})).toOption

#guard (bodyFrom [.player] (json% {destroyTarget: {slot: 0}})).isNone
#guard (bodyFrom [creatureSlot] (json% {destroyTarget: {slot: 1}})).isNone
#guard (bodyFrom [.anyNumberOfPlayers] (json% {drawCards: {who: {target: {slot: 0}}, amount: 1}})).isNone
#guard bodyFrom [creatureSlot] (json% {modifyTargetUntilEndOfTurn: {slot: 0, delta: {power: 3, toughness: 3}}}) ==
  some growthBody
#guard bodyFrom [] (json% {putCounters: {objects: "source", kind: "plusOne", count: 2}}) ==
  some {instructions := [.putCountersBy .source .plusOne (.constant 2)]}
#guard bodyFrom [.player, .anyNumberOfPlayers] (json% {drawCards: {who: "targetedPlayers", amount: 2}}) ==
  some (AbilityBody.withTargets [.player, .anyNumberOfPlayers] fun _ group => [.drawCards (.group group) 2])

private def oldContinuation (op : Json) (choices : List (Option Target)) : Option BoundInstruction :=
  (fromJson? (json% {op: $op, targets: $choices})).toOption

-- A pre-refactor prompt carries only flat, already-rechecked targets. An
-- invalidated object remains invalid; an old group retains its frozen members.
#guard (oldContinuation (json% {destroyTarget: {slot: 1}}) [some (.player .one), none]).any fun b =>
  b.targets.values == [.single (some (.player .one)), .single none]
#guard (oldContinuation (json% {drawCards: {who: "targetedPlayers", amount: 2}}) [none, some (.player .two)]).any fun b =>
  b.targets.values == [.single none, .single (some (.player .two)), .players [.two]]
#guard (TargetBindings.ofList? [.player] [.players [.one]]).isNone

-- Load the old inline Kindled Fury declaration inside a whole saved position.
-- Check the full state after announcing targets and paying, passing, and resolving.
private def furyTrace : Option Bool := do
  let face ← XMage.catalog.find? (·.name == "Kindled Fury")
  let oldBody := AbilityBody.withTarget creatureSlot fun target => [
    .untilEndOfTurn (.target target) (.stats ⟨1,0⟩), .untilEndOfTurn (.target target) (.keyword .firstStrike)]
  let fury := {face with abilities := [.text (.spell oldBody)]}
  let bear : Card Text := {printed := grizzlyBears, owner := .two, place := .battlefield .two}
  let inHand : Card Text := {printed := fury, owner := .one, place := .hand}
  let mana := Mana.colored .red
  let initial : State Text := {cards := [bear, inHand], mana := ⟨[mana], []⟩}
  let decl := json% {text: {definition: {spell: {body: {
    targetSlots: [$(toJson creatureSlot)], instructions: [
      {modifyTargetUntilEndOfTurn: {slot: 0, delta: {power: 1, toughness: 0}}},
      {untilEndOfTurn: {objects: {target: {slot: 0}}, change: {keyword: {value: "firstStrike"}}}}
    ]}}}}}
  let printed := (toJson fury).setObjVal! "abilities" (.arr #[decl])
  let saved := (toJson initial).setObjVal! "cards" (.arr #[toJson bear, (toJson inHand).setObjVal! "printed" printed])
  let decoded ← (XMage.decodeState saved).toOption
  let target := Target.object ⟨0,0⟩
  let move := Move.act .one (.cast ⟨1,0⟩ [target]) {spent := [mana]}
  let stacked : State Text := {initial with
    mana := .both []
    spellsCastThisTurn := ⟨1,0⟩
    manaSpentCastingThisTurn := ⟨1,0⟩
    cards := [bear, {inHand with
      generation := 1, objectTimestamp := 1, place := .stack .one [target], castingChoice := some (.byAction .ordinary),
      castRecord := some ⟨.one, .sorceryTime, some (.hand .one)⟩,
      manaSpentToCast := [mana],
      declaredCost := some {
        base := some {mana.exact := [mana]}, adjustments := [], choices := {}
        total := {mana.exact := [mana]}}}]}
  let effect : Effect Text := {
    layer := .ptModify, selector := .ref ⟨0,0⟩, timestamp := 2, change := .addStats ⟨1,0⟩
    duration := .untilEndOfTurn, resolvedFrom := stacked.stack.head? }
  let done := {stacked with
    cards := [bear, {inHand with place := .graveyard, generation := 2, objectTimestamp := 4}]
    effects := [effect, {effect with layer := .ability, change := .grantKeyword .firstStrike, timestamp := 3}]}
  let castState ← play? book decoded move
  let passed ← play? book castState (.act .one .pass)
  let resolved ← play? book passed (.act .two .pass)
  return decoded == initial && castState == stacked && passed == {stacked with passed := true, window := .priority .two} &&
    resolved == done

#guard furyTrace == some true

end Qedh.Tests.TargetBindings
