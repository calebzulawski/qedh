# XMage play sequences

In the Cancel fixture, Bob casts Grizzly Bears and Alice counters it before it resolves. XMage checks that both spells reached their owners’ graveyards. In the Deathbloom Thallid fixture, Shock kills the creature and its death trigger creates a Saproling. Both sequences run from setup through every source assertion. [Cancel](suite/cards/single/m21/CancelTest.json) · [Deathbloom Thallid](suite/cards/single/m21/DeathbloomThallidTest.json)

```sh
lake test -- --case 'CancelTest#counterTargetSpell'
python3 scripts/xmage_suite.py --show 'ScavengeTest#ScavengeWithVaroz'
lake test
```

The focused runner accepts a unique `Class#method` or a fully qualified name. It builds the replay driver, then reads the selected fixture and its dependencies, including inherited setup. It runs the same Lean replay and assertions as the full suite. It returns exit code 0 on a pass, 2 on a skip, and 1 on a failed assertion or unknown or ambiguous case name.

A skip prints the first blocker the translator encountered and the pinned upstream link. Use `--show` to see the original steps alongside the diagnostic. For example, the Varolz case currently stops at step 4 when fixture setup requests a missing card declaration. Steps are numbered from one within the test or named helper. The importer records the same diagnostic in the fixture’s `skip` field.

[enabled.json](enabled.json) lists additional cases verified against the generated catalog. The checked-in source steps and assertions are preserved. On every replay, Lean checks that the additional cases use fully translated cards in their fixture setup.

```sh
lake exe testSequences --playable-names > /tmp/qedh-playable-names.json
python3 scripts/xmage_suite.py --for-lean --probe /tmp/qedh-playable-names.json > /tmp/qedh-xmage-candidates.json
lake test -- --candidate 'FirstStrikeTest#firstStrikeAttacker'
```

The probe translates skipped cases that use fully modeled setup cards. Run candidates individually to verify their assertions before adding them to the enabled list.

Midnight Crusader Shuttle attacks after Grizzly Bears crews it. Bob declines to sacrifice a creature. Alice takes control of his Hill Giant, taps it, and makes it attack him. XMage checks that Hill Giant is tapped and that Bob has 14 life. [Pinned play sequence](suite/combat/EnterAttackingThatPlayerTest.json)

Five Switcheroo games check different controllers, a shared controller, either target leaving in response, and an earlier Act of Treason expiring. Two Tree of Perdition games check the exchange of an opponent’s life total with the Tree’s toughness. Returning the Tree to hand and casting it again restores its printed toughness. In these permissive fixtures, an omitted mandatory single target can be inferred when exactly one candidate satisfies the declared slot. [Switcheroo](suite/cards/control/ExchangeControlTest.json) · [Tree of Perdition](suite/cards/single/emn/TreeOfPerditionTest.json)

With Mana Flare in play, Alice taps her only Island for blue, then casts Vedalken Mastermind for two blue. XMage checks that the Mastermind reached the battlefield. The exact mana-type activation comes from the upstream test. [Mana Flare](suite/cards/mana/ManaFlareTest.json)

## Reading the JSON

The imported `steps` preserve the order in which the Java test configures XMage. `give` places a card in the initial position. A `turn` instruction schedules an action or observation. `choose` supplies an answer to a prompt. XMage's `setStopAt` and `execute()` appear as `stopAt` and `run`. For a supported fixture, the adapter translates that schedule into advances to priority, individual moves, and an advance to the checkpoint. `expectLife`, `expectCount`, `expectStats` and `expectTapped` record XMage’s expected results. Alice and Bob correspond to XMage’s player A and player B. An attempted action can be rejected during play.

Card names, counts and targets appear directly on ordinary plays. A `ref` names a local or shared binding. `let` introduces a binding. `call` names a helper, and `uses` lists shared fixtures by class name. Their fields, hooks and helper bodies appear in `context`. Each class lives under `suite` at its package path with the common `org.mage.test` prefix removed. For specialized operations, `arguments` and `options` retain the upstream argument order. `do` contains a nested script. Java-only expressions and statements retain their source text for future translation into executable Lean semantics.

Three Void Winnower games check a rejected Jayemdae Tome, a rejected Blaze with X equal to three, and a successful Blaze with X equal to four. For the two rejected casts the upstream test catches an exception identifying the scheduled spell and target. At the original priority window the adapter checks the legalizer for every payment choice on the printed mana symbols. Each announcement must be illegal. Subsequent observations read that same position. [Imported sequences](suite/cards/rules/CantCastTest.json)

## Coverage and provenance

The import selects 7,795 declared play sequences and eight inherited variants from 8,592 JUnit test declarations in XMage’s `Mage.Tests/src/test/java`. Each class records its repository, revision and Java path. Each test supplies its method name and line range. An inherited test identifies both its concrete fixture and its defining class. The manifest records file hashes and case counts. XMage’s MIT license accompanies the fixtures. [Pinned upstream module](https://github.com/magefree/mage/tree/f25dc2a1a59601c0f17fcf4363c1c708a909b130/Mage.Tests) · [Manifest](manifest.json) · [License](LICENSE.txt)

Selection follows calls into test helpers and inherited setup. A case qualifies when it runs a game with a scripted play or player choice, checks declared combatants, checks multiple scheduled points, or runs across turns and checks a board or player outcome. Scripted mulligan games also qualify. The import omits infrastructure suites for rollback, load, performance, dialogs, tournaments and the test API, as well as fixtures that drive a game solely to test the client, logs or AI infrastructure. Static queries such as counting the mana available from three Forests fall outside the play-sequence selection. This is a source-based selection. Dynamically dispatched Java code can require individual review.

Kitchen Finks blocks Wurmcoil Engine, dies and returns with a -1/-1 counter. XMage checks its new stats and both life totals. In a separate game Cower in Fear kills Strangleroot Geist, and XMage checks that the returning Geist is 3/2. [Persist combat](suite/cards/abilities/keywords/PersistTest.json) · [Undying after Cower in Fear](suite/cards/abilities/keywords/UndyingTest.json)

Master Thief enters, targets the only artifact, and gains control of Bob’s Accorder’s Shield. XMage checks the permanents controlled by each player on turn three. [Master Thief sequence](suite/cards/continuous/MasterThiefTest.json)

Two Act of Treason replays steal a creature until end of turn, then cast Cloudshift on it. The returned creature remains under Alice’s control on the following turn. [Silvercoat Lion](suite/cards/abilities/flicker/CloudshiftTest.json) · [Elite Vanguard](suite/cards/control/ExileAndReturnUnderYourControlTest.json)

Five layer replays check the ordering of type and ability changes. Blood Moon and Urborg enter in both orders. Each run checks the types of both nonbasic lands and Bob’s available mana. Two Magus of the Moon games verify the mana ability granted by Chromatic Lantern. A separate game casts Animate Land and then Ovinize on Urborg and checks its resulting types and stats. [Land-type changes](suite/cards/continuous/LandTypeChangingEffectsTest.json) · [Urborg, Animate Land and Ovinize](suite/cards/continuous/LayerTests.json)

Two Noble Stand cases check which player gains life when a creature blocks. In the Palace Guard case, the guard blocks two different attackers and triggers Noble Stand once. XMage queues the guard’s two damage amounts without naming recipients. The replay checks the source assertion for every legal mapping of those amounts. [Original play sequences](suite/cards/triggers/BlocksAllTriggeredAbilityTest.json)

Mana Vapors keeps a land tapped. Misstep and Exhaustion also keep Reassembling Skeleton tapped after it enters its controller’s battlefield between resolution and untap. The original fixtures check the affected permanents individually. [Untap sequences](suite/cards/rules/DontUntapTest.json)

Alice casts three copies of Time Warp on successive turns and then casts Serra Avenger on turn four. XMage checks all three copies in her graveyard and the Avenger on her battlefield. [Extra-turn sequence](suite/cards/cost/custom/SerraAvengerTest.json)

Eater of Days makes Alice skip her next two turns. XMage checks that both artifacts are still in play and that the Shrine of Boundless Growth has exactly one charge counter by the first main phase of turn five. This fixture exercises the Shrine’s upkeep trigger. [Skipped-turn sequence](suite/turnmod/SkipTurnTest.json)

Two Otherworldly Journey games check that the exiled creature returns at the next end step with a counter, and that a later Cloudshift returns it without that counter. Glimpse of Nature checks both players’ final hands after its controller casts two creatures and an opponent casts one. [Otherworldly Journey](suite/cards/triggers/DelayedTriggerTest.json) · [Glimpse of Nature](suite/cards/triggers/delayed/GlimpseOfNatureTest.json)

Three Subtle Strike games choose the first mode, the second mode, and both modes. The Java fixture supplies mode numbers, the decision to stop choosing, and each target. Each game checks both creatures’ power and toughness after resolution. [Subtle Strike sequences](suite/cards/modal/OneOrBothTest.json)

Two Blizzard Specter games supply Bob’s mode choice after he attacks. The replay checks the actual combat damage trigger before it announces that mode. XMage checks both life totals and the hand, battlefield or graveyard positions that distinguish returning Silvercoat Lion from discarding Pillarfield Ox. [Upstream sequences and assertions](suite/cards/modal/ModalTriggeredAbilityTest.json)

One mana-pool sequence taps a Mountain, checks that Alice has exactly one red mana in her pool, and spends it on Lightning Bolt. Another sequence waits for three Lightning Bolts to resolve before checking both players’ life totals in the same end step. [Mana pool](suite/cards/mana/ManaPoolTest.json) · [End-step life checks](suite/cards/single/grn/ThousandYearStormTest.json)

Three static-ability cases check different parts of the layer evaluator. Ghostfire deals damage without triggering Dragon’s Claw. Game-Trail Changeling keeps changeling after Nameless Inversion removes all its creature types. Wonder stops granting flying from the graveyard when Demolish destroys its owner's Island. [Ghostfire](suite/cards/triggers/ColorCausedTriggerTest.json) · [Changeling](suite/cards/abilities/keywords/ChangelingTest.json) · [Wonder](suite/cards/continuous/WonderTest.json)

The Skullspore Nexus activation doubles Grizzly Bears’ power to 4 and leaves its toughness at 2. Two ordinary castings of Fangs of Kalonia check the Bears at 4/4 after the first spell and 8/8 after the second. Gratuitous Violence doubles creature damage, including the life gained from lifelink, and leaves Lightning Bolt’s damage at 3. The Nexus cost reduction, its death trigger and the overload casting of Fangs are outside these replays. [Nexus](suite/cards/single/lci/TheSkullsporeNexusTest.json) · [Fangs](suite/cards/single/mh3/FangsOfKaloniaTest.json) · [Gratuitous Violence](suite/cards/single/ons/GratuitousViolenceTest.json) · [Lifelink](suite/cards/replacement/DamageEffectsTest.json)

Three Jace, Architect of Thought cases use the same +1 declaration. The upstream assertions check loyalty, attacker power and life totals, including a second opposing turn and an attack after Dreadbore destroys Jace. The two-attacker case still needs the upstream “Until” choice for ordering the simultaneous triggers. [XMage sequences and provenance](suite/cards/single/rtr/JaceArchitectOfThoughtTest.json)

Two Obeka sequences check the life gained from additional upkeeps after combat, the tapped attacker, the absence of an extra draw, and when Soulmender can activate. Paradox Haze adds an upkeep inside the enchanted player’s beginning phase, giving Verdant Force another token. Reset untaps Bob’s four Islands after Alice’s upkeep. [Obeka](suite/cards/single/otj/ObekaSplitterOfSecondsTest.json) · [Paradox Haze](suite/cards/enchantments/ParadoxHazeTest.json) · [Reset](suite/cards/abilities/oneshot/counterspell/ResetTest.json)

Of 7,803 imported cases, 304 are enabled and 7,499 are skipped, including 102 ignored upstream. Defenders of Humanity checks that the original permanent spell and its copy each create a token for X = 1. [CostTagCopyCloneTests](suite/cards/copy/CostTagCopyCloneTests.json) The Sundial sequence activates the artifact in response to Disenchant, checks that Disenchant was exiled, and verifies both hand sizes after cleanup and the next draw. [Sundial of the Infinite](suite/cards/abilities/other/EndTurnEffectTest.json) Three Dryad Militant sequences check where Lightning Bolt and Terminate go after resolution. [Dryad Militant](suite/cards/replacement/DryadMilitantTest.json) Two Brain Maggot sequences check temporary exile, including the return to hand when Lightning Bolt kills the source. The Mesmeric Fiend sequence chooses Bloodflow Connoisseur from the opponent’s revealed hand, kills the Fiend with Lightning Bolt, and checks both graveyards, the returned card and the exile count. [Mesmeric Fiend](suite/cards/triggers/dies/BrainMaggotTest.json) The Norn’s Annex case pays life for an attack and checks the two final life totals. [Norn’s Annex](suite/cards/single/nph/NornsAnnexTest.json) Three Bone Splinters sequences check the graveyards and both players’ life totals after the caster sacrifices either a separate creature or the death-trigger source itself. [Blood Artist](suite/cards/triggers/dies/BloodArtistTest.json) Three Panharmonicon sequences check the life gained by its controller, the life gained by an opponent, and a land entering the battlefield. [Panharmonicon](suite/cards/replacement/PanharmoniconTest.json) Three shield-counter sequences check damage from Lightning Bolt, combat with a double striker, and destruction by Murder. [Shield counters](suite/cards/replacement/ShieldCounterTest.json) The Turn to Frog sequence checks that Craw Wurm is −1/1 after both Turn to Frog and Public Execution resolve. [Turn to Frog](suite/cards/single/m12/TurnToFrogTest.json)

XMage’s repeated-X case casts Chalice of the Void with X equal to one and checks its charge counter at the beginning of combat. A scheduled permanent-counter check reads the named permanent controlled by the checking player. XMage reads zero if no permanent matches. If several matches have different counts, replay reports the ambiguity in their iteration order. [Repeated-X case](suite/cards/continuous/UnboundFlourishingTest.json)

Five Vivien, Arkbow Ranger sequences exercise her first loyalty ability. They check the loyalty increase with no targets and the final creature stats when the controller assigns both counters to one creature or one to each of two creatures. The split case also checks that both creatures gain trample. Each JSON `assignTo` step records the target and amount supplied upstream. These games use Vivien’s ability from the generated library catalog. [XMage Vivien sequences](suite/cards/planeswalker/VivienTest.json)

Three Feast of the Victorious Dead games record two deaths. Alice sacrifices Fanatical Firebrand to deal lethal damage to Memnite. XMage checks that Alice ends at 22 life with no creature to receive counters, with both counters on one creature, or with one counter on each of two creatures. [Feast play sequences](suite/cards/single/mat/FeastOfTheVictoriousDeadTest.json)

Impelled Giant taps Hurloon Minotaur to pay its activation cost. XMage names the Minotaur in a queued choice, then checks that it is tapped and the Giant is 5/3 at the beginning of combat. [Impelled Giant sequence](suite/cards/abilities/other/ImpelledGiantTest.json)

Two scavenge sequences exile Deadbridge Goliath from the graveyard and verify that Silvercoat Lion becomes 7/7. With Embalmer’s Tools in play, XMage also checks that five Forests tapped and one stayed untapped. Both Deadbridge Goliath cases passed individually. The two cases in which Varolz grants scavenge are still skipped. [Scavenge sequences](suite/cards/abilities/keywords/ScavengeTest.json)

Morbid Plunder returns both copies of Grizzly Bears to hand in one instruction, giving Willow Geist one counter. Two Bojuka Bog games use the player target chosen in the upstream script. Exiling the opponent’s graveyard puts no counter on Willow Geist. Desecrated Tomb creates no Bat when only lands leave its controller’s graveyard, then creates one when Grizzly Bears and Shock leave together. [XMage graveyard sequences](suite/cards/triggers/CardsLeaveGraveyardTriggeredAbilityTest.json)

Three copied-counterspell sequences redirect the copy to the original counterspell. Lightning Bolt then resolves, and the original counterspell reaches its owner’s graveyard, library or exile. The library case checks the zone. A separate Lean proof checks the top position. [XMage sequences](suite/cards/abilities/oneshot/counterspell/CounterspellTest.json) · [Lean proof](../../QedhTests/CounterAndSacrifice.lean)

The combat-cost sequences record whether the attacker agreed to pay. The two-Propaganda case also records which cost source the attacker selected first. Replay checks those choices against the actual charges, then checks the defending player's life and how many Plains tapped. Ghostly Prison has separate paid and declined attacks using the same available mana. [Propaganda sequences](suite/cards/replacement/PropagandaTest.json) · [Ghostly Prison sequences](suite/cards/restriction/CantAttackTest.json)

Khenra Eternal attacks in two afflict sequences. The defending player finishes at 19 after Llanowar Elves blocks, and at 18 after taking unblocked combat damage. The four-player Windshaper Planetar sequence still requires a live third player to receive the redirected attack. [Afflict cases](suite/cards/abilities/keywords/AfflictTest.json) · [Windshaper Planetar](suite/cards/single/clb/WindshaperPlanetarTest.json)

Six BattleDuelTest sequences cast Invasion of Belenon, attack it, block for it, try attacking a protected Siege, change its controller, or defeat it and cast Belenon War Anthem. The replay checks the controller and protector separately and follows the back-face casting choice through resolution. [Translated sequences](suite/cards/battle/BattleDuelTest.json) · [Pinned Java source](https://github.com/magefree/mage/blob/f25dc2a1a59601c0f17fcf4363c1c708a909b130/Mage.Tests/src/test/java/org/mage/test/cards/battle/BattleDuelTest.java)

XMage’s requirement tests also exercise these three combats. Juggernaut attacks without a scripted attack and deals 5 damage past Wall of Tanglecord. Prized Unicorn forces an unscripted block by Silvercoat Lion and both die. Joraga Invocation requires two attackers to be blocked when only one defender is available. The script assigns that blocker to Pillarfield Ox and checks the unblocked Lion’s damage, both attackers’ stats and the graveyards. [Attack requirement](suite/cards/requirement/AttackRequirementTest.json) · [Block requirements](suite/cards/requirement/BlockRequirementTest.json)

Four Trap Runner games make an attacker blocked without assigning a blocking creature. Somberwald Alpha gives the attacker +1/+1. Bob stays at 20 life in three games and falls to 13 against the trampling Yavimaya Wurm. XMage starts permanents placed on the battlefield by its setup helper free of summoning sickness, which lets Bob tap Trap Runner on Alice’s first turn. [Translated sequences](suite/combat/BecomesBlockedTest.json) · [Pinned battlefield setup](https://github.com/magefree/mage/blob/f25dc2a1a59601c0f17fcf4363c1c708a909b130/Mage/src/main/java/mage/util/CardUtil.java#L1258-L1272)

Cloudshift resolves in response to Lightning Bolt. Elite Vanguard returns as a new object and survives the Bolt aimed at its previous generation. [Cloudshift](suite/cards/abilities/flicker/CloudshiftTest.json)

Ghostfire Blade checks equip legality with no creature, after casting Alpha Myr, and after untapping two Forests. The discount makes the final equip affordable and the Myr becomes 4/3. [Ghostfire Blade](suite/cards/single/ktk/GhostfireBladeTest.json)

Divine Visitation replaces both Goblins from Dragon Fodder with Angels. The XMage sequence checks the permanent and graveyard counts, creature type, Angel and Goblin subtypes, white and red color membership, and 4/4 power and toughness. [Divine Visitation](suite/cards/triggers/DivineVisitationTest.json)

Two Demonic Vigor sequences check the zone-change counts on Dryad Sophisticate as a permanent and as a card, including after casting and returning it a second time. XMage numbers a freshly added hand card from one. The adapter preserves that initial generation and compares the observed counts at the original combat and main-phase checkpoints. [Demonic Vigor](suite/cards/triggers/ReturnToHandEffectsTest.json) · [XMage counter initialization](https://github.com/magefree/mage/blob/f25dc2a1a59601c0f17fcf4363c1c708a909b130/Mage/src/main/java/mage/game/GameState.java#L1518-L1525)

Two Daybreak Coronet cases cast it on a Silvercoat Lion already enchanted by Holy Strength. In the second game Bob destroys Holy Strength. The fixture checks that the Coronet also reaches Alice’s graveyard. [Daybreak Coronet](suite/cards/single/fut/DaybreakCoronetTest.json)

Three sequences exercise power and toughness. Lightning Bolt reaches the graveyard in time for Tarmogoyf to survive. Primal Clay enters as a 3/3 in one game and a flying 2/2 in another. The adapter matches XMage’s form description against the choices offered by the resolving spell and checks the original postconditions. [Lightning Bolt](suite/cards/abilities/oneshot/damage/LightningBoltTest.json) · [Primal Clay](suite/cards/replacement/entersBattlefield/PrimalClayTest.json)

Two Chalice of the Void sequences announce X equal to one. One casts a second Chalice past the first one's trigger. The other checks whether Mental Misstep can target the Chalice on the stack. [Chalice of the Void](suite/cards/single/mrd/ChaliceOfTheVoidTest.json)

Meddling Mage sequences check whether choosing a name prevents a cast and whether a nonland name can come from the back or Adventure face of a land. A queued name is checked against the current Lean decision. When several permanents or replacement effects have the scripted name, each matching branch must pass the remaining observations. [Meddling Mage](suite/cards/restriction/MeddlingMageTest.json) · [Choosing an alternate face](suite/cards/rules/ChooseCardNameCharacteristicsTest.json) · [Isamaru and the legend rule](suite/cards/rules/LegendRuleTest.json)

The draw sequences check individual and whole-instruction replacements, turn limits, and life loss from drawing with an empty hand. The adapter can bind string and integer parameters in private fixture helpers and expand loops over supplied string arguments. [Draw replacements](suite/cards/replacement/DrawEffectsTest.json) · [Spirit of the Labyrinth](suite/cards/watchers/SpiritOfTheLabyrinthTest.json)

Other passing cases cover land entry, spell damage and damage multipliers, countering, destruction, counters, tokens, temporary effects, combat declarations, first strike, the legend rule, poison from infect, and counters triggered by spell life gain or combat lifelink. [Infect](suite/cards/abilities/keywords/InfectTest.json) · [Ageless Entity](suite/cards/single/dst/AgelessEntityTest.json). [First strike](suite/combat/FirstStrikeTest.json) · [Combat declarations](suite/combat/CantAttackOrBlockAloneTest.json) · [Legend rule](suite/sba/PlaneswalkerRuleTest.json)

The Flame Spill cases distinguish lethal damage from destruction. Excess reaches the creature’s controller even when the creature has indestructible. The Safe Passage and Ethereal Haze games check both combat and spell damage after prevention. In fixtures with duplicate attackers, XMage binds a blocker’s unindexed attacker name to the first matching attacker in battlefield entry order. [Excess damage cases](suite/cards/damage/ExcessDamageTest.json) · [Prevention cases](suite/cards/prevention/PreventAllDamageTest.json) · [Pinned name lookup](https://github.com/magefree/mage/blob/f25dc2a1a59601c0f17fcf4363c1c708a909b130/Mage.Tests/src/test/java/org/mage/test/player/TestPlayer.java#L251-L306)

Two Revered Elder replays check finite prevention. One spends the shield on a Shock. In the other, the shield ability resolves above Desert Sandstorm, then Cloudshift returns a fresh Elder before the damage spell resolves. Both checks require the named permanent to be present with one damage marked. [Translated replays](suite/cards/prevention/PreventDamageToSourceTest.json)

Five Harm’s Way replays choose a damage source as the spell resolves. They cover damage from a spell, an attacker, and Magma Phoenix’s dies trigger after it leaves the battlefield. The Wild Slash case redirects unpreventable damage. The Lava Burst case checks its restriction on redirection from creatures and redirects its damage from a player. [Translated replays](suite/cards/replacement/redirect/HarmsWayRedirectDamageTest.json)

Runed Halo chooses Silvercoat Lion as the enchantment enters. The Lion attacks on turn two, and its combat damage is prevented. XMage checks that the protected player stays at 20 life. [Translated replay](suite/cards/protection/gain/RunedHaloTest.json)

Three Apostle’s Blessing replays use the queued answer to choose green, black, or artifacts and check whether Titanic Growth can target the creature. Flickering Ward chooses white and remains attached. Order of the Stars chooses white when cast, dies to red damage, then chooses red when Reanimate returns it. [Apostle’s Blessing](suite/cards/protection/gain/GainProtectionTest.json) · [Flickering Ward](suite/cards/protection/FlickeringWardTest.json) · [Order of the Stars](suite/serverside/cards/abilities/ProtectionFromColorTest.json)

The Exquisite Blood sequence attacks with Elite Vanguard and Memnite. Bob loses three life in one combat damage step and Alice gains three from the trigger. The upstream case uses strict choices and checks both final totals. [Translated game](suite/cards/single/avr/ExquisiteBloodTest.json) · [Pinned Java test](https://github.com/magefree/mage/blob/f25dc2a1a59601c0f17fcf4363c1c708a909b130/Mage.Tests/src/test/java/org/mage/test/cards/single/avr/ExquisiteBloodTest.java#L138-L157)

Five cost-modification cases exercise the order of increases, reductions and minimums. Thalia and Helm of Awakening let Alice cast Lightning Bolt with one Mountain. Trinisphere raises the final mana payment to three. The Arcane Melee cases cast Flow of Ideas with four Islands or with one Island and three copies of the enchantment, then check the resulting hand. [Tax and minimum cases](suite/cards/cost/modification/CostModificationTest.json) · [Arcane Melee cases](suite/cards/cost/modification/ArcaneMeleeTest.json) · [Thalia case](suite/cards/cost/modification/ThaliaGuardianOfThrabenTest.json)

In the Manabarbs sequence, Alice taps seven Mountains to cast Ball Lightning and Lightning Elemental. Seven damage triggers leave Alice at 13 life, combat leaves Bob at 10, and Ball Lightning sacrifices itself at the beginning of the end step. XMage checks both life totals and both creatures’ battlefield counts at the start of turn two, before untapping. [Translated sequence](suite/cards/single/lea/ManabarbsTest.json) · [Pinned source](https://github.com/magefree/mage/blob/f25dc2a1a59601c0f17fcf4363c1c708a909b130/Mage.Tests/src/test/java/org/mage/test/cards/single/lea/ManabarbsTest.java#L26-L45)

The Crucible of Worlds sequences check graveyard land plays, the one-land limit and the inability to cast a creature from the graveyard under that permission. The Azusa sequence plays three Forests and checks that the fourth is illegal. [Crucible land plays](suite/cards/abilities/other/CrucibleOfWorldsTest.json) · [Playability before and after Crucible resolves](suite/cards/asthough/PlayLandsFromGraveyardTest.json) · [Azusa’s additional land plays](suite/cards/single/m21/AzusaLostButSeekingTest.json)

The Lithoform Engine sequence checks playability twice in the same main phase. Its first ability has no legal target while Lightning Bolt is on the stack and becomes legal when Prodigal Pyromancer’s activation is there. In the Twincast sequence the player chooses the original Counterspell as the copy’s new target. The replay checks the final life totals and all three graveyard assertions. [Lithoform Engine](suite/cards/targets/TargetActivatedOrTriggeredAbilityTest.json) · [Twincast and Counterspell](suite/cards/abilities/oneshot/counterspell/CounterspellTest.json)

The Griselbrand emblem sequence installs the battlefield abilities of the card on an emblem, checks the starting hand, activates the emblem in the command zone, then checks the hand count, life total and command-object count at end step. The adapter follows the pinned implementation of the upstream fixture helper. [Play sequence](suite/cards/emblems/EmblemOfCardTest.json) · [EmblemOfCard](https://github.com/magefree/mage/blob/f25dc2a1a59601c0f17fcf4363c1c708a909b130/Mage/src/main/java/mage/game/command/emblems/EmblemOfCard.java)

Six strict Preordain sequences distinguish both cards on top, both on the bottom, and one in each position. The replay adapter takes the bottom selections and placement order from XMage’s choice queues. After the draw it checks the specified hand count and every library position using the pinned Java helper’s length and ordering assertions. The seventh case in that class uses Graven Lore and Matoya, Archon Elder and remains skipped. [Pinned XMage source](https://github.com/magefree/mage/blob/f25dc2a1a59601c0f17fcf4363c1c708a909b130/Mage.Tests/src/test/java/org/mage/test/cards/abilities/oneshot/library/ScryTest.java) · [Translated sequences](suite/cards/abilities/oneshot/library/ScryTest.json)

Five Curate sequences use the same library partition input. They check both cards going to the graveyard, either card going to the graveyard, and both possible orders when both cards stay on top. Each sequence checks the subsequent draw and exact library order. [Translated sequences](suite/cards/abilities/oneshot/library/SurveilTest.json)

Two Merfolk Branchwalker sequences check that a revealed nonland can stay on top and that an empty library still produces an exploration. Both check counters on Branchwalker and Wildgrowth Walker as well as the life gained from Walker’s trigger. [Translated sequences](suite/cards/abilities/keywords/ExploreTest.json)

Two Hypnotic Grifter sequences activate its connive ability and select a hand card after the draw. One discards a Plains and the other discards a Ledger Shredder. Both check the resulting hand, graveyard and creature stats. [Translated sequences](suite/cards/abilities/keywords/ConniveTest.json)

Six Azog sequences choose the target of the enters ability after the spell resolves. They check which player amasses and when Azog’s controller draws, including with an indestructible target. The response cases change the target’s power or blink the target before the trigger resolves. [Translated sequences](suite/cards/single/hob/AzogMoriasRuinTest.json)

The proliferate sequence resolves Battlegrowth, Grim Affliction and Steady Progress. For this non-strict fixture the adapter follows the pinned ComputerPlayer choice of every eligible item on the chooser’s side. The separate graft sequence casts Sporeback Troll and checks its two entry counters and final stats. [Proliferate sequence](suite/cards/abilities/keywords/ProliferateTest.json) · [Graft sequence](suite/cards/abilities/keywords/GraftTest.json) · [Pinned choice policy](https://github.com/magefree/mage/blob/f25dc2a1a59601c0f17fcf4363c1c708a909b130/Mage.Server.Plugins/Mage.Player.AI/src/mage/player/ai/ComputerPlayer.java#L136-L193)

Three modular replays check entry counters and the optional placement on the only legal target. Puncture Blast also checks that the same state-based action batch can remove opposing counters and put their holder into the graveyard. The evolve replay casts Mindeye Drake and checks that Cloudfin Raptor receives a counter. [Modular replays](suite/cards/abilities/keywords/ModularTest.json) · [Evolve replay](suite/cards/abilities/keywords/EvolveTest.json)

The Spectacle replays check both prices of Spikewheel Acrobat and verify when the alternative becomes available. The Prowl replays cast Auntie’s Snitch after a Goblin deals combat damage, including a case with Goblin Warchief’s cost reduction. The Surge replay checks the damage trigger on Tyrant of Valakut after the player pays its surge cost. [Spectacle replays](suite/cards/abilities/keywords/SpectacleTest.json) · [Prowl replays](suite/cards/abilities/keywords/ProwlTest.json) · [Surge replay](suite/cards/abilities/keywords/SurgeTest.json)

Three Rite of Belzenlok replays check entry lore, chapter rewards across turns, and the final sacrifice. Flicker starts a fresh Saga at chapter I, and Boomerang returns the Saga while its final chapter is on the stack. With Barbara Wright granting Read Ahead, three other replays choose the starting chapter and check that earlier chapters are skipped. [Saga replays](suite/cards/enchantments/SagaTest.json) · [Read Ahead replays](suite/cards/enchantments/ReadAheadTest.json)

In the Widespread Panic replay Alice resolves Untamed Wilds. The non-strict fixture records no land choice, so the adapter checks every legal single-card answer and failure to find. It supplies one reproducible Fisher–Yates shuffle per branch and checks the original three zone assertions in all 72 final positions. Shuffle outcomes are sampled by the replay adapter. The Lean rule accepts every permitted permutation. The Knowledge Exploitation companion case remains skipped. [Pinned XMage test](https://github.com/magefree/mage/blob/f25dc2a1a59601c0f17fcf4363c1c708a909b130/Mage.Tests/src/test/java/org/mage/test/cards/triggers/ShuffleTriggeredTest.java#L15-L36) · [Translated sequence](suite/cards/triggers/ShuffleTriggeredTest.json)

The combat adapter groups simultaneous declarations and checks them with the Lean rules. In a non-strict XMage script with an unspecified damage allocation or legend choice, it follows every legal alternative for the supported decisions and checks subsequent assertions in each resulting position. Strict scripts require the recorded choices whenever a decision has several outcomes. [Adapter](../../QedhTests/XMage.lean) · [Pinned XMage scripted player](https://github.com/magefree/mage/blob/f25dc2a1a59601c0f17fcf4363c1c708a909b130/Mage.Tests/src/test/java/org/mage/test/player/TestPlayer.java)

Memory Plunder targets Divination in Bob’s graveyard during Alice’s upkeep. The two strict sequences check both graveyards and Alice’s hand after she accepts or declines the cast. An accepted cast draws two cards for Alice and returns Divination to Bob’s graveyard. [Pinned XMage source](https://github.com/magefree/mage/blob/f25dc2a1a59601c0f17fcf4363c1c708a909b130/Mage.Tests/src/test/java/org/mage/test/cards/single/shm/MemoryPlunderTest.java#L20-L56) · [Translated sequences](suite/cards/single/shm/MemoryPlunderTest.json)

The two Necromaster Dragon sequences check combat damage, Zombie creation and the opponent’s graveyard count after the controller pays or declines. Bob’s shuffled library contains Plains and Mountains. Only its top two cards can be touched before the scheduled stop. The adapter checks all four possible pairs of names and both graveyard orders when the payment is made. [Pinned XMage source](https://github.com/magefree/mage/blob/f25dc2a1a59601c0f17fcf4363c1c708a909b130/Mage.Tests/src/test/java/org/mage/test/cards/single/dtk/NecromasterDragonTest.java#L22-L57) · [Translated sequences](suite/cards/single/dtk/NecromasterDragonTest.json)

The standard XMage fixture starts on turn one with 71 Mountains in each library and skips the opening draw in test mode. The adapter builds that starting position from the fixture, then schedules supported plays and observations through the public Lean play API. It accepts a whole game based on its operations, card definitions, and fixture contract. A rejected move or false expectation fails the case. [Replay adapter](../../QedhTests/XMage.lean) · [Upstream deck](https://github.com/magefree/mage/blob/f25dc2a1a59601c0f17fcf4363c1c708a909b130/Mage.Tests/RB%20Aggro.dck) · [Upstream game initialization](https://github.com/magefree/mage/blob/f25dc2a1a59601c0f17fcf4363c1c708a909b130/Mage/src/main/java/mage/game/GameImpl.java#L1385-L1395)

## Replay from a saved position

`lake test -- --replay position.json` runs a JSON file with `start` and `steps`. The start object is a Lean `State` snapshot. Provide the cards and any nondefault fields, including the active player and priority holder. A card's `printed` field accepts a catalogue name or a full face. Model snapshots can also carry stack entries, mana, waiting triggers, combat assignments, object generations, and active effects. The adapter preserves an explicit position even when one player has already passed. A pending entry or delayed trigger stores its inherited cost value in `inheritedX`. Older snapshots that omit this field load with zero. Older snapshots can reconstruct the current combat’s declared destinations from their attackers. Earlier combats and departed attackers’ prior defending players require the saved history fields.

```json
{
  "start": {
    "turn": 8, "step": "postcombatMain", "active": "two",
    "window": {"priority": {"holder": "two"}},
    "cards": [
      {"printed": "Island", "owner": "two", "place": "hand"},
      {"printed": "Forest", "owner": "two", "place": "hand"}
    ]
  },
  "steps": [
    {"expectLegal": {"player": "Bob", "playLand": "Island"}, "equals": true},
    {"player": "Bob", "playLand": "Island"},
    {"expectCount": "battlefield", "player": "Bob", "card": "Island", "equals": 1},
    {"expectLegal": {"player": "Bob", "playLand": "Forest"}, "equals": false}
  ]
}
```

Each move checks its legality in the current state and supplies the successor to the next line. An illegal move fails the script at that line. `expectLegal` tests the same move and keeps the state, including its priority holder and stack. Here Bob uses his land play on Island, so the Forest in his hand becomes illegal to play this turn.

`playLand` finds a legal named land in any permitted zone. A named `cast` selects a card from the player’s hand. A named cast can specify a permanent or spell by name, or a player with `"target": {"player": "Bob"}`, and uses `Play.prepareCast?` to choose a payment. A missing or ambiguous name is a script error. Use `{"move": …}` with a Lean `Move` to specify exact object references, payments, combat declarations, and other choices. `expectLegal` accepts this form too and checks the specified payment.

A cast leaves the spell on the stack. Use `{"pass": "Bob"}` for one priority pass. When a script needs a later step, `{"advanceTo": {"turn": 8, "step": "end step"}}` takes the intervening automatic moves and reports a required choice if it cannot reach the destination. The saved-position example illustrates the replay interface and lives outside the XMage validation corpus.

## Reproducing the import

Use a clean copy of the pinned `Mage.Tests` module. The importer verifies its content hash, parses the Java syntax tree, and checks discovery against a separate traversal of all test annotations. The regeneration dependencies are only needed for this command. Ordinary test runs use the checked-in JSON and Python’s standard library.

```sh
python3 -m venv /tmp/qedh-xmage-import
/tmp/qedh-xmage-import/bin/pip install -r scripts/xmage-requirements.txt
/tmp/qedh-xmage-import/bin/python scripts/import_xmage.py /path/to/mage/Mage.Tests --check
```

Omit `--check` to regenerate the files after editing the translator. The source pin, selection and mappings live in the [importer](../../scripts/import_xmage.py).

In the Undying Evil sequence, Elite Vanguard gains undying before Last Gasp resolves. XMage checks that one Vanguard is on the battlefield, has one +1/+1 counter and is 3/2. [Pinned XMage sequence](https://github.com/magefree/mage/blob/f25dc2a1a59601c0f17fcf4363c1c708a909b130/Mage.Tests/src/test/java/org/mage/test/cards/abilities/keywords/UndyingTest.java#L57-L81)

Two Drudge Skeletons sequences activate its ability twice. One checks survival after each of the first two Lightning Bolts and death after the third. The other blinks the Skeletons and checks that the returning creature dies to the first Bolt. A third sequence checks that Necrobite saves Elite Vanguard tapped while Craw Wurm dies to deathtouch. [Drudge Skeletons sequences](suite/cards/replacement/RegenerateTest.json) · [Necrobite sequence](suite/cards/abilities/oneshot/regenerate/NecrobiteRegenerateTest.json)

Coercion lets Alice choose one of Bob’s two Islands. The Liliana’s Caress sequence checks both players’ life totals and the locations of the Island, enchantment and spell. [Upstream sequence and assertions](suite/cards/abilities/keywords/DiscardTest.json)
