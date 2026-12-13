# qedh

Magic, quod erat demonstrandum

Qedh aims to translate the Magic Comprehensive Rules into Lean. The first playable fragment is a two-player constructed game with basic lands, creatures, and a targeted instant. Its acceptance test starts with two 60-card decks and ends when a player loses the game. The reference edition is effective November 6, 2026. [Rule coverage and source map](RULES.md) · [Official rules](https://media.wizards.com/2026/downloads/MagicCompRules%2020261106.txt)

The clause ledger covers all nine chapters. Run `python3 scripts/cr_coverage.py --core` to measure the shared two-player rules, or add `--section 103` to inspect each core starting-game clause and its evidence. The duel API also supports limited pools, sideboarding, ordered mulligan decisions and opening-hand actions. [Two-player core](RULES.md#two-player-core) · [Pregame transitions](Qedh/Rules/CR103Mulligans.lean) · [Match transitions](Qedh/Rules/CR100Matches.lean)

## Check a change

With Elan installed, Lake uses the version in `lean-toolchain`. The Lean model uses the standard library. The test driver also uses Python 3 to read the JSON fixtures.

```sh
lake run check Qedh.Rules.CR608Resolution QedhTests.TargetRules
lake test
```

Use `lake run check` with module names to check those files and their imports while editing. With no module names, it builds the library. `lake test` checks the full proof suite, then builds and runs the native replay driver and audits the evidence ledger. Both commands default to two Lean workers and share a build lock within the checkout. Set `LEAN_NUM_THREADS` to adjust the worker count.

## Play through the example

```sh
lake exe qedh
```

White and green each play 28 basic lands and four copies of eight spells. Most creatures have only power and toughness. Flying, reach, and vigilance exercise different combat rules. Giant Growth exercises targeting, responding with an instant, layers, and cleanup. The example gives both players particular shuffle outcomes and choices. One pair of creatures trades in combat. In a later combat, green saves a blocker with Giant Growth. White ultimately wins on turn 15. Every move uses the same checker available to callers. [Decklists](Qedh/Decks.lean) · [Complete game](Qedh/ExampleGame.lean)

## Step through a position

Import `Qedh.Rules` for the formal judgments and their checked transition function. Import `Qedh.Play` for the player-facing operations. The umbrella import `Qedh` also supplies the example card pool.

Pass any modeled `State` to `Play.act` to check and take one player action. It returns the successor or a rejection carrying the move and its turn and step. This example starts with Bob holding priority in his second main phase on turn eight.

```lean
import Qedh
open Qedh Qedh.Cards

def bobMain : State Text where
  turn := 8
  active := .two
  step := .postcombatMain
  window := .priority .two
  cards := [{ printed := forest, owner := .two, place := .hand }]

def landPlay := Action.playLand ⟨0, 0⟩

#eval isLegal book bobMain .two landPlay  -- true, Bob still has the land in hand
def afterLand := Play.act book bobMain .two landPlay

#eval afterLand.toOption.map (fun s => s.landsPlayed .two)    -- some 1
#eval afterLand.toOption.map (fun s => (Play.nextStep book s).state.step)
-- some TurnStep.endStep
```

| To do this | Use |
| --- | --- |
| Check whether a cast can be proposed through timing and target selection, before testing affordability | `canProposeCast book state actor card targets` |
| Check whether a fully specified move would succeed, including its payment | `(play? book state move).isSome` |
| Inspect who has priority, which combat declaration is due, or which rules checkpoint comes next | `Play.decision state` |
| Inspect a suspended procedure, its chooser and its request | `state.procedure` and `state.resolutionOffer? book` |
| Apply an exact move, including trigger ordering, payment, or a state-based action | `Play.applyMove book state move` |
| Pass priority and inspect the mana announcement and the resulting transfer, resolution or step end | `Play.passWithAnnouncement book state actor` |
| Identify which stack objects a legal cast or activation responds to | `Play.response? book state move` |
| Prepare a land play or a special action granted by a card, including its payment | `Play.prepareSpecialMove? book state actor action` |
| Inspect a combat declaration’s individual charges or find a move that pays for it | `CombatDeclaration.prepare` or `Play.prepareCombat?` |
| Find a concrete move for casting a spell, including which sources to tap | `Play.prepareCast? book state actor spell targets` |
| Let both players pass through the rest of the current step or turn | `Play.nextStep book state` or `Play.nextTurn book state` |
| Advance to a particular step or player's priority | `Play.advance book state (.atStep ⟨turn, step⟩)` or `Play.advance book state (.priority ⟨turn, step⟩ actor)` |

Advancing returns a position, a list of moves, and a stop reason. On `.needsChoice`, use the returned position to declare attackers, choose targets, or make the requested decision. The default asks about available attackers and blockers. Pass `.decline` to choose an empty declaration when legal. A unique mandatory declaration proceeds automatically. If several declarations can satisfy the maximum number of requirements and declining is illegal, advancement returns the choice to the player. A skipped step, a game-ending event, or exhaustion of the move budget also returns the position reached. Lean proves that replaying the returned moves from the input state produces exactly that position, including when advancement stops early. [Public play API and proof](Qedh/Play.lean) · [Rules relation](Qedh/Game.lean)

A card can declare a yes/no choice as `Instruction.chooseBetween .controller onYes onNo`. Each branch is ordinary instruction data and can ask another question. To answer, call `play? book state (.confirm .one true)`. The state keeps the chooser, bound branch instructions and remaining text, so a proof can inspect the choice before either branch runs. [Nested choices through the play API](QedhTests/Procedures.lean)

Declare a state trigger with `AbilityText.triggered (.state condition) body`. A matching condition records an occurrence in `state.waiting`. When building a snapshot by hand, use `state.observeStateTriggers book` to capture conditions already true in that position. [State trigger proofs](QedhTests/StateTriggers.lean)

## Read an XMage play sequence

In one first-strike case, Goblin Piker attacks into Grizzly Bears. Kindled Fury gives the attacker +1/+0 and first strike after blockers are declared. XMage checks that the Bears die, the Piker survives, and it still has first strike in the second main phase. [Read the sequence](testdata/xmage/suite/combat/FirstStrikeTest.json)

```sh
python3 scripts/xmage_suite.py --show 'FirstStrikeTest#firstStrikeGainedAttacker'
```

`lake test` checks the Lean proof modules, audits the rulebook evidence links, and reports XMage passes, failures and whole-case skips. [Corpus, provenance and reproduction instructions](testdata/xmage/README.md)

You can also start at a saved position and write each move in play order. A JSON step such as `{"player":"Bob","playLand":"Island"}` takes effect immediately. Wrap the same step in `expectLegal` to check it while keeping the current position. [Runnable JSON format and example](testdata/xmage/README.md#replay-from-a-saved-position)

## Generate the Oracle catalog

`import Qedh` makes every record in the pinned Scryfall Oracle Cards export available through `Qedh.Cards.Library`. The catalog ships as generated Lean and builds offline. The bundled input retains the fields used by the importer for every record in the December 12, 2026 export. The proof and XMage replay tests use the same catalog. [Snapshot provenance](carddata/oracle-cards.json) · [Library API](Qedh/Cards/Library.lean)

```sh
python3 scripts/import_scryfall.py carddata/oracle-cards.jsonl.gz .
lake run check Qedh.Cards.Library
```

To generate from another snapshot, pass the complete **Oracle Cards** bulk export as the input. The importer accepts plain or gzipped JSON Lines and legacy JSON arrays. [Scryfall bulk data](https://scryfall.com/docs/api/bulk-data)

`Qedh.Cards.Library.entries` retains each record's identifiers, layout, faces, and Oracle text. Name lookups select a preferred face when names repeat. Use `Library.entryByOracleId?` to retrieve a specific record. The parser recognizes shared keywords and a limited set of spell effects, triggers, and mana abilities. Child of Night gets the same `.keyword .lifelink` as any other parsed lifelink ability. An explicit override matches Thragtusk's leave-the-battlefield paragraph and refers to a typed Lean ability. Other overrides are pinned to the exact Oracle text of a face or paragraph. To add support, extend the parser or register a reviewed ability program. The script generates the card records and attaches the abilities. [Importer](scripts/import_scryfall.py) · [Thragtusk override](Qedh/Oracle/Overrides.lean) · [Reviewed ability programs](Qedh/Cards/Programs.lean) · [Review file](scripts/scryfall_model_reviews.json)

Unsupported abilities remain in the card's ordered `abilities` list as `.pending` slots with their Oracle text. A slot uses the printed keyword or ability word when available and a numbered label otherwise. Use `Library.draftFace?` to inspect the translated part of a card and `Library.playableFace?` to look up normal single-face cards whose abilities and fields have all been translated. For example, the Shrine of Boundless Growth retains its translated charge trigger and a pending slot for the mana ability. [Catalog types](Qedh/Oracle/Catalog.lean)

## Ask a rules question

```lean
import Qedh
open Qedh Qedh.Cards

def bears : Card Text :=
  { printed := grizzlyBears, owner := .one, place := .battlefield .one,
    controlledSinceTurnBegan := some .one }

def combat : State Text :=
  { cards := [bears], step := .attackers, window := .turnAction }

def attack := Action.attack [⟨0, 0⟩]

#eval isLegal book combat .one attack  -- true
example : Legal book combat .one attack := by decide
example : ¬ Legal book combat .two attack := by decide
#eval (play? book combat (.act .one attack)).map (fun s => s.cards.map Card.tapped)
-- some [true]
```

`Legal` judges a proposed action. For a cast, activation, or combat declaration with a cost, it checks affordability. `Transitions` relates a state, a fully specified move, and its successor. The move supplies the sources to tap and the mana to spend, so different payments can leave different resources available. A combat damage move supplies the attacker's allocation when several blockers are involved. A state-based action (SBA) move supplies the relative graveyard order for simultaneous deaths and the survivors required by the legend rule. When a resolving spell mills several cards, the library owner supplies `Move.orderGraveyard` before resolution continues. When triggers are waiting, each player in active-player-first order supplies their trigger order and targets. [Legality](Qedh/Legality.lean) · [Transitions](Qedh/Game.lean)

For a modal spell, pass the printed mode indices to the same cast API. For example, `Play.prepareCast? book state actor spell [ox, lion] (modes := [[0, 1]])` chooses both modes of Subtle Strike. The Ox gets −1/−1 until end of turn and the Lion gets a +1/+1 counter. Each inner list belongs to one modal paragraph. The stack card stores the selection in `chosenModes`. [Card declaration](Qedh/Cards.lean) · [XMage games](testdata/xmage/suite/cards/modal/OneOrBothTest.json)

A waiting modal trigger carries its full definition in `AbilityProgram.awaitingModes`. A `stackTriggers` move supplies its choices once state-based actions are complete. The resulting `chosenModes` program remains available for proofs after the source leaves play. [Modal abilities](QedhTests/ModalAbilities.lean)

A cast or activation can carry `CostChoices` for an authorized alternative, optional additions and hybrid reduction halves. The resulting stack object records a `CostDeclaration` with the source object, ability and rule occurrence for each adjustment. A permanent can retain the cast’s choices and the actual mana spent when the spell resolves. A resolving instruction can use `Instruction.ifPaysCost` or `Instruction.unlessPays` and resume after the payer’s decision. [Cost semantics](Qedh/Rules/CR118Costs.lean) · [Casting and resolution examples](QedhTests/Costs.lean)

A spell declares kicker, multikicker, bargain or buyback with `AbilityText.castAddition`. Put one entry per chosen payment in `CostChoices.spellAdditions`. Use `spellIfPaid` for paragraphs with conditional targets and `modalSpellIfPaid` for a conditional mode limit. Entry counters and triggered abilities can read the count for a particular linked cost. [Casting and entry examples](QedhTests/SpellAdditions.lean)

A card declares flashback, retrace, jump-start or escape with `Ability.graveyardCast`. Use `CastMethod.fromGraveyard` with the ability index and permission to cast it. The cast record stores its origin zone. A spell can use `ObjectFilter.castFrom` to match that origin, and an entering permanent can read whether it escaped. [Graveyard casting examples](QedhTests/GraveyardCasting.lean)

Storm, gravestorm and prowess use the normal triggered-ability procedure. Storm reads prior casts by both players, and gravestorm reads battlefield-to-graveyard moves when its trigger resolves. For a batch of targeted copies, submit each assignment with `Move.chooseCopyTargets` in bottom-to-top order. The full batch joins the stack after the last choice. Use `Trigger.castsOrCopies` for abilities such as magecraft. [Copy and trigger examples](QedhTests/Storm.lean)

For convoke, improvise, and delve, supply the objects in `Payment.substitutions`. Each choice covers one unit of the locked mana cost. Use `Payment.spellOrder` to place the mana component before or after other supported casting costs. For example, `[.zone 0, .mana]` lets delve use the new graveyard incarnation from a discard cost. `Play.prepareCast?` can find a complete payment, including these choices. [Payment examples](QedhTests/ManaSubstitutions.lean)

For conspire, teamwork, and harmonize, supply the creatures for each locked tap group in `CostChoices.spellTapPayments`. Use `.tap groupIndex` in an explicit `Payment.spellOrder`. Declare conspire with `Ability.conspire`, teamwork with `AbilityText.castAddition`, and harmonize with `Ability.graveyardCast`. Tap receipts record the group and the creatures that paid it. `Trigger.tapsForTeamwork` checks the tap's payment cause. `Trigger.expends` matches when actual mana spent on spells crosses the declared threshold during the turn. [Tap payment examples](QedhTests/SpellTapPayments.lean) · [Expend examples](QedhTests/Expend.lean)

Declare web-slinging and sneak with `Ability.stackAlternative` and select the occurrence with `CastMethod.usingAlternative`. Use `.origin index` for an acquired ability that follows the card to the stack under a zone permission. Declare beam me up with `Ability.graveyardCast`. For all three methods, supply `(0, creatureRef)` in `CostChoices.zonePayments`. The return receipt stores the creature's mana value and defending target immediately before it leaves. [Return casting examples](QedhTests/ReturnCasting.lean)

Declare `Ability.cycling` with a price and an optional type filter. A cycle pays the source discard and records the activation identity in the discard event. Use `AbilityText.whenCycled` on the cycled card or `Trigger.cycles` on an observer. Transmute and reinforce use the same hand activation procedure. A card discarded into its graveyard can use `Ability.graveyardCast (.mayhem price)` while its current turn stamp holds. [Hand ability and mayhem proofs](QedhTests/HandAbilities.lean)

Use `Ability.fading` or `Ability.vanishing` to supply entry counters and their triggered abilities. Declare suspend as `.text (.specialAction (.suspend n cost))`. The same declaration supplies the exile triggers and the optional play on the last time counter. An activation can require removing a stated number of counters from its source using `ActivationCost.removeCountersFromSource`. [Counter and suspend proofs](QedhTests/TimeCounters.lean)

Use `Ability.cumulativeUpkeep` or `Ability.echo` with a typed resolution cost. The repeated price keeps each mana symbol choice and zone payment component. A zone payment answer names each component and its object in payment order. Echo consults control acquisitions and actual upkeep beginnings, including consecutive upkeeps within one turn. [Upkeep cost proofs](QedhTests/UpkeepCosts.lean)

Use `Ability.ward` with a typed resolution cost. The occurrence retains the targeting player and stack identity. Casts, activations, trigger announcements, copies, and target changes use the same definition of a newly acquired target. Create a Royal Role with `.predefined .royalRole` to grant ward to its enchanted creature. [Targeting and ward proofs](QedhTests/Ward.lean)

`Plays` composes transitions into finite game histories. Lean proves that `play?` accepts a move with successor `t` exactly when the transition relation holds, and that `replay` accepts a trace exactly when it has a `Plays` derivation. Every player-action transition entails `Legal`. These theorems concern the implemented fragment. Conformance to the printed rules is tracked separately for each entry. [Proofs](Qedh/Game.lean) · [Regression positions](QedhTests/BasicPlay.lean)

## Compare states and inspect effects

With decidable equality on ability identifiers, Lean can decide equality of whole snapshots, as well as `Transitions book s move t` and `Plays book s moves t` for a specified endpoint. Snapshot equality is structural. It includes per-player fields, object generations, list order, and the selector, modification, timestamp, layer, and duration of each active effect. An effect created during resolution also retains the stack object that produced it, including its chosen targets. The rulebook is a separate value. Compare `(book, state)` pairs when the ruleset is also part of the question.

```lean
import Qedh
open Qedh Qedh.Cards

def sameSnapshot [DecidableEq α] (s t : State α) : Bool := decide (s = t)

def temporaryBoost (e : Effect α) : Option (Ref × Stats) :=
  match e.selector, e.change, e.duration with
  | .ref r, .addStats delta, .untilEndOfTurn => some (r, delta)
  | _, _, _ => none

example (r : Ref) (stamp : Nat) :
    temporaryBoost (growthEffect (α := Text) r stamp) = some (r, ⟨3, 3⟩) := rfl
```

## Define an ability and inspect the stack

A face has one ordered list of abilities. Each entry can be a keyword, a tap-for-mana ability, an inline definition, or a name in a finite rulebook. Definitions distinguish static rules, spell instructions, activated abilities with a cost, and triggered abilities with an event condition. An ability can declare where it functions. The rulebook also supplies emblem definitions whose abilities become part of game state when an effect creates an emblem. Spell, activated, and triggered abilities share the same target slots and instructions. For example, all three of these abilities reuse one body.

```lean
import Qedh
open Qedh Qedh.Cards

def boost : AbilityBody := AbilityBody.withTarget creatureSlot fun creature =>
  [.untilEndOfTurn (.target creature) (.stats ⟨1, 1⟩)]

def boostSpell : Ability Text := .text (.spell boost)
def tapToBoost : Ability Text := .text (.activated { tapSource := true } boost)
def boostOnEntry : Ability Text := .text (.triggered .selfEnters boost)

def triggerEvent? : StackObject α → Option GameEvent
  | .ability e => match e.ability.origin with
    | .trigger _ event => some event
    | .activation .. => none
  | .spell .. => none

example [DecidableEq α] (rules : Rulebook α) (e : StackedAbility α) :
    (StackObject.ability e).bodies? rules = e.ability.program.bodies? := rfl
```

Use `AbilityBody.withTargets [.player, .anyNumberOfPlayers]` with `fun player group => …` to name two operands. Lean checks that each instruction uses a declared slot of the required kind. A card stores the resulting syntax, and a suspended instruction stores a checked binding for every slot. Each body has its own scope. A flat cast or activation announcement currently supports one variable-size group across its bodies.

`s.stack` lists every stack object in resolution order. A card-backed spell exposes its current derived face and chosen targets. An ability instance records its own ID, source generation, occurrence on the source, optional rulebook key, controller, origin, and body. Waiting triggers retain that data in `s.waiting` until their controllers choose targets and put them onto the stack. The ability proofs follow a response that kills an activation's source and a creature whose entry triggers outlive it. The effect proofs follow Giant Growth from its rulebook entry through resolution and cleanup. [Ability syntax](Qedh/Abilities.lean) · [Stack](Qedh/Rules/CR405Stack.lean) · [Ability proofs](QedhTests/Abilities.lean) · [Effect proofs](QedhTests/Inspection.lean)

A zone-changing instruction can bind the new object for the rest of its resolution. Cloudshift uses one announced target and one local result. Both remain inspectable while a choice is pending.

```lean
def blink (target : TargetRef slots .object) : Instruction slots :=
  .bindObject (.exile (.object target)) fun exiled =>
    .putOnBattlefield exiled .controller
```

An object operand has two interpretations. Actions use `live?`, which checks the exact generation. Characteristic reads use `information?`, which can also consult last known information retained by the resolving ability. The common proofs cover old-target invalidation, public move results, and reads from departed event subjects. [Zone changes](Qedh/Rules/CR400Zones.lean) · [Operand semantics](Qedh/Rules/CR107Numbers.lean) · [Declaration and replay proofs](QedhTests/ObjectReferences.lean)

## How the project grows

The model defines players, steps, zones, object identity, and characteristics. Numbered modules under `Qedh/Rules/` give those objects their rules. Cross-rule judgments combine the modules. A new card can combine existing ability constructors in its printed data. A new kind of event, cost, or instruction needs a constructor and shared semantics in the governing rule module. The trigger vocabulary covers battlefield entry and death. Activation costs include mana, tapping the source, and loyalty symbols. [Model](Qedh/Model.lean) · [Ability vocabulary](Qedh/Abilities.lean) · [Cards](Qedh/Cards.lean)

Setup accepts the starting player, decklists, shuffle permutations, and mulligan choices. This exposes possible outcomes to proofs and makes full games reproducible. The state is omniscient. Hidden-information strategies and probabilities of shuffle outcomes are separate questions.

Untamed Wilds opens a library search during resolution. The searching player can cast Panglacial Wurm, finish finding a basic land, and shuffle before either player receives priority. Aven Mindcensor limits which cards the searcher can inspect and cast. Spell copies can now resolve independently, and a resolving instruction can offer a card copy for casting. Spells and stacked abilities can be targeted, countered, copied, and given new targets. Open areas include modal and divided announcements, Aura targeting and attachment, general replacement and prevention effects, and attacks on battles. One static ability can declare several changes across layers, retain its original recipients, and finish applying after it loses the ability. Within a layer, effects can depend on another effect changing their source, recipients or P/T operands. [Wurm theorem](Qedh/Examples.lean) · [Search through resolution](QedhTests/Search.lean) · [Rule index and next milestones](RULES.md)
