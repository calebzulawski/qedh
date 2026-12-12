import Qedh.Decks
import Qedh.Rules.CR702Scavenge
import Qedh.Rules.CR702Graft
import Qedh.Rules.CR702Modular
import Qedh.Rules.CR715Sagas

namespace Qedh.Tests.XMage
open Cards

def platinumAngel : Face Text where
  name := "Platinum Angel"
  types := [.artifact,.creature]
  subtypes := [.classified .creature "Angel"]
  cost := some {generic := 7}
  stats := some ⟨4,4⟩
  abilities := [.keyword .flying,.text (.staticRules {prohibitions := [
    .gameResult .lose .controller, .gameResult .win .opponents]})]

def laboratoryManiac : Face Text :=
  {Decks.creature "Laboratory Maniac" .blue 2 1 2 2 ["Human","Wizard"] with
   abilities := [.text (.staticRules {drawReplacements := [
     {when_ := .emptyLibrary, instead := [.win .drawer]}]})]}

private def costRule (rule : CostRule) : Ability Text := .text (.staticRules {costRules := [rule]})

private def creatureExplores (revealed : ExploreMatch := .any) : Trigger :=
  .explores .controller (.matching (.hasType .creature)) revealed

private def wildgrowthWalker : Face Text :=
  {Decks.creature "Wildgrowth Walker" .green 1 1 1 3 ["Elemental"] with
    abilities := [.text (.triggered (creatureExplores) {
      instructions := [.putCounters .source .plusOne 1,.changeLife .controller 3]})]}

private def merfolkBranchwalker : Face Text :=
  {Decks.creature "Merfolk Branchwalker" .green 1 1 2 1 ["Merfolk","Scout"] with
    abilities := [.text (.triggered .selfEnters {instructions := [.explore .source]})]}

private def grifterConnive : AbilityText :=
  .activated {mana.generic := 3} {instructions := [.connive .source]}

private def hypnoticGrifter : Face Text :=
  {Decks.creature "Hypnotic Grifter" .blue 0 1 1 2 ["Human","Rogue"] with
    abilities := [.text grifterConnive]}

private def ledgerShredder : Face Text :=
  {Decks.creature "Ledger Shredder" .blue 1 1 1 3 ["Bird","Advisor"] with
    abilities := [.keyword .flying,.text (.triggered (.castsNth .everyone 2) {instructions := [.connive .source]})]}

def azog : Face Text :=
  let creature := ObjectDescription.permanent.select (.hasType .creature)
  let enter := AbilityBody.withTarget (.objectGroup (.upTo 1) (.otherObject creature)) fun target =>
    let victim := ObjectOperand.onlyMember target
    let amass := Instruction.withPlayer (.controllerOfObject victim) fun player =>
      .sequence (.amass (.specified player) (.classified .creature "Goblin") (.powerOf victim))
        (Instruction.withPlayer .controller fun controller =>
          if player == controller then .drawCards .controller 1 else .nothing)
    [.sequence (.destroyObject victim) amass]
  {Decks.creature "Azog, Moria's Ruin" .black 2 1 1 3 ["Goblin","Soldier"] with
    supertypes := [.legendary], abilities := [.text (.triggered .selfEnters enter)]}

private def darksteelSentinel : Face Text :=
  {name := "Darksteel Sentinel", types := [.artifact,.creature], subtypes := [.classified .creature "Golem"],
    cost := some {generic := 6}, stats := some ⟨3,3⟩,
    abilities := [.keyword .flash,.keyword .vigilance,.keyword .indestructible]}

private def nicanzil : Face Text :=
  {Decks.creature "Nicanzil, Current Conductor" .green 0 1 2 3 ["Merfolk","Scout"] with
    supertypes := [.legendary], colors := [.green,.blue], cost := some {exact := [.colored .green,.colored .blue]},
    abilities := [
      .text (.triggered (creatureExplores .land) {instructions := [
        .withSelection (.cardsIn .hand .controller (.hasType .land)) (.optionalOne .controller)
          (.putOnBattlefield (.onlyMember .boundObjects) .controller (tapped := true))]}),
      .text (.triggered (creatureExplores .nonland) {instructions := [.putCounters .source .plusOne 1]})]}

private def entersTapped (when_ : EntryCondition) : Ability Text :=
  .text (.staticRules { entersTappedIf := [when_] })

private def dual (name : String) (a b : Color) (when_ : EntryCondition) : Face Text where
  name
  types := [.land]
  abilities := [entersTapped when_, .tapForMana (.colored a), .tapForMana (.colored b)]

private def basic (name : String) (subtype : Subtype) : Face Text :=
  { forest with name, subtypes := [subtype] }

private def instant (name : String) (color : Color) (generic symbols : Nat) (body : AbilityBody) : Face Text where
  name
  types := [.instant]
  colors := [color]
  cost := some { generic, exact := List.replicate symbols (.colored color) }
  abilities := [.text (.spell body)]

def lavaSpike : Face Text :=
  {instant "Lava Spike" .red 0 1 (AbilityBody.withTarget (.damagePlayerOr .planeswalker) fun target =>
    [.damageTarget target 3]) with types := [.sorcery], subtypes := [.classified .spell "Arcane"]}

def torrentOfStone : Face Text :=
  let spell := instant "Torrent of Stone" .red 3 1
    (AbilityBody.withTarget creatureSlot fun target => [.damageTarget (target.asDamage) 4])
  {spell with subtypes := [.classified .spell "Arcane"], abilities := spell.abilities ++ [
    .text (.splice (.hasSubtype (.classified .spell "Arcane")) {
      moves := List.replicate 2 (.choose .sacrifice (.subtype .mountain))})]}

private def harmsWay : Face Text := instant "Harm's Way" .white 0 1
  (AbilityBody.withTarget .anyDamageTarget fun destination =>
    let recipients := DamageRecipientMatch.either (.player .controller) (.permanent (.matching .any .controller))
    [.redirectDamage {recipient := recipients} (.target destination) (some 2) .untilEndOfTurn (some .controller)])

private def magmaPhoenix : Face Text :=
  {Decks.creature "Magma Phoenix" .red 3 2 3 3 ["Phoenix"] with abilities := [
    .keyword .flying,
    .text (.triggered .selfDies {instructions := [
      .damageEach (.permanents (.hasType .creature)) (.constant 3) (some .eachPlayer)]}),
    .text (.scoped (.only [.graveyard]) (.activated {mana := {generic := 3,exact := [.colored .red,.colored .red]}}
      {instructions := [.returnToHand .source]}))]}

private def wildSlash : Face Text := instant "Wild Slash" .red 0 1
  (AbilityBody.withTarget .anyDamageTarget fun target =>
    let large := ObjectFilter.both (.hasType .creature) (.neg (.statAtMost .power .current 3))
    let ferocious := RuleCondition.atLeast (.countControlled .controller large) (.constant 1)
    [.ifCondition ferocious (.createDamageRule ⟨.cannotPrevent,{}⟩ .untilEndOfTurn),.damageTarget target 2])

private def lavaBurst : Face Text :=
  let body := AbilityBody.withTarget .anyDamageTarget fun target =>
    let damageToCreature : DamagePattern := {dealer := .thisObject, recipient := .permanent (.matching (.hasType .creature))}
    [.createDamageRule ⟨.cannotPrevent,damageToCreature⟩ .untilEndOfTurn,
      .createDamageRule ⟨.cannotRedirect,damageToCreature⟩ .untilEndOfTurn,
      .dealDamage ⟨.source,.target target,.announcedX⟩]
  {instant "Lava Burst" .red 0 1 body with
    types := [.sorcery]
    cost := some {exact := [.colored .red], symbols := [.variable]}}

private def serraAngel : Face Text :=
  {Decks.creature "Serra Angel" .white 3 2 4 4 ["Angel"] with abilities := [.keyword .flying,.keyword .vigilance]}

private def birdsOfParadise : Face Text :=
  {Decks.creature "Birds of Paradise" .green 0 1 0 1 ["Bird"] with abilities := [.keyword .flying,
    .tapForMana (.colored .green) [.colored .white,.colored .blue,.colored .black,.colored .red]]}

private def runedHalo : Face Text :=
  let link : AbilityLink := ⟨"Runed Halo", none⟩
  {name := "Runed Halo", types := [.enchantment], colors := [.white],
    cost := some {exact := [.colored .white,.colored .white]},
    abilities := [.linked link (.staticRules {chooseNameAsEnters := some .any}),
      .protectsPlayer .controller .chosenName (some link)]}

private def orderOfTheStars : Face Text :=
  let link : AbilityLink := ⟨"Order of the Stars",none⟩
  {Decks.creature "Order of the Stars" .white 0 1 0 1 ["Human","Cleric"] with
    abilities := [.keyword .defender, .linked link (.staticRules {chooseColorAsEnters := true}),
      .keyword (.protection (.chosenColor link))]}

private def flickeringWard : Face Text :=
  let link : AbilityLink := ⟨"Flickering Ward",none⟩
  {name := "Flickering Ward", types := [.enchantment], subtypes := [.classified .enchantment "Aura"],
    colors := [.white], cost := some {exact := [.colored .white]},
    abilities := [.enchant (.permanent (.hasType .creature)),
      .linked link (.staticRules {chooseColorAsEnters := true}),
      .bearerGrants (.hasType .creature) (.keyword (.protection (.chosenColor link) .grantingAura)),
      .text (.activated {mana.exact := [.colored .white]} {instructions := [.returnToHand .source]})]}

private def apostlesBlessing : Face Text :=
  let body := AbilityBody.withTarget
    (.controlledObject .controller (.both (.inZone .battlefield) (.either (.hasType .artifact) (.hasType .creature))))
    fun target =>
      let grant := fun quality => Instruction.untilEndOfTurn (.target target) (.keyword (.protection quality))
      [.chooseAmongColors .controller (fun color => grant (.characteristic (.hasColor color)))
        (some (grant (.characteristic (.hasType .artifact))))]
  {name := "Apostle's Blessing", types := [.instant], colors := [.white],
    cost := some {generic := 1, symbols := [.phyrexian .white]}, abilities := [.text (.spell body)]}

private def reanimate : Face Text :=
  let body := AbilityBody.withTarget (.inPrivateZone .graveyard .everyone (.hasType .creature)) fun card =>
    [.withNumber (.objectQuantity (.object card) .manaValue)
      (.sequence (.putOnBattlefield (.object (card.weaken (binder := .numberResult))) .controller)
        (.adjustLife .controller .lose (.bound .boundNumber)))]
  {instant "Reanimate" .black 0 1 body with types := [.sorcery]}


private def belzenlokCleric : TokenSpec :=
  {subtypes := [.classified .creature "Cleric"], colors := [.black], stats := some ⟨0,1⟩}

private def belzenlokDemon : Face Text where
  name := "Demon Token"
  types := [.creature]
  subtypes := [.classified .creature "Demon"]
  colors := [.black]
  stats := some ⟨6,6⟩
  abilities := [.keyword .flying,.keyword .trample,
    .text (.triggered (.begins .controller (.step .upkeep)) {instructions := [
      .ifPaysCost .controller .mandatory (.zonePayments [.chooseOther .sacrifice (.hasType .creature)])
        .nothing (.damagePlayer .controller 6)]})]

private def riteOfBelzenlok : Face Text where
  name := "Rite of Belzenlok"
  types := [.enchantment]
  subtypes := [.classified .enchantment "Saga"]
  colors := [.black]
  cost := some {generic := 2, exact := [.colored .black,.colored .black]}
  abilities := Ability.chapters [1,2] {instructions := [.createTokens .controller belzenlokCleric 2]} ++ [
    Ability.chapter 3 {instructions := [.createNamedTokens .controller (.oracleCard "Demon Token") 1]}]

private def barbaraWright : Face Text :=
  {Decks.creature "Barbara Wright" .white 1 1 1 3 ["Human","Advisor"] with
    supertypes := [.legendary], abilities := [.continuous {
      selector := .subtype (.classified .enchantment "Saga"), controllers := .controller, change := .keyword .readAhead}]}

private def flicker : Face Text :=
  {instant "Flicker" .white 1 1 (AbilityBody.withTarget
    (.object (.both (.inZone .battlefield) (.neg .isToken))) fun permanent =>
      [.bindObject (.exile (.object permanent)) fun exiled => .putOnBattlefield exiled (.ownerOf exiled)])
    with types := [.sorcery]}

private def boomerang : Face Text := instant "Boomerang" .blue 0 2
  (AbilityBody.withTarget (.object (.inZone .battlefield)) fun permanent => [.returnToHand (.target permanent)])

def voltCharge : Face Text := instant "Volt Charge" .red 2 1
  (AbilityBody.withTarget .anyDamageTarget fun target => [.damageTarget target 3,.proliferate])

private def battlegrowth : Face Text := instant "Battlegrowth" .green 0 1
  (AbilityBody.withTarget creatureSlot fun target => [.putCounters (.target target) .plusOne 1])

private def grimAffliction : Face Text := instant "Grim Affliction" .black 2 1
  (AbilityBody.withTarget creatureSlot fun target => [.putCounters (.target target) .minusOne 1,.proliferate])

private def steadyProgress : Face Text := instant "Steady Progress" .blue 2 1
  {instructions := [.proliferate,.drawCards .controller 1]}

private def sporebackTroll : Face Text :=
  let markedCreature := ObjectDescription.permanent.select (.both (.hasType .creature) (.hasCounter .plusOne))
  let regenerate := AbilityBody.withTarget (.object markedCreature) fun target => [.regeneration (.target target)]
  {Decks.creature "Sporeback Troll" .green 3 1 0 0 ["Troll","Mutant"] with
    abilities := Ability.graft 2 ++ [.text (.activated {mana := {generic := 1,exact := [.colored .green]}} regenerate)]}

def contagionEngine : Face Text :=
  {name := "Contagion Engine", types := [.artifact], cost := some {generic := 6}, abilities := [
    .text (.triggered .selfEnters (AbilityBody.withTarget .player fun target =>
      [.putCounters (.controlledBy (.target target) (.hasType .creature)) .minusOne 1])),
    .text (.activated {mana.generic := 4,tapSource := true} {instructions := [.proliferate,.proliferate]})]}

private def arcboundBruiser : Face Text := {
  name := "Arcbound Bruiser", types := [.artifact,.creature], subtypes := [.classified .creature "Golem"],
  cost := some {generic := 5}, stats := some ⟨0,0⟩, abilities := Ability.modular 3}

private def arcboundHybrid : Face Text := {
  name := "Arcbound Hybrid", types := [.artifact,.creature], subtypes := [.classified .creature "Beast"],
  cost := some {generic := 4}, stats := some ⟨0,0⟩, abilities := .keyword .haste :: Ability.modular 2}

private def punctureBlast : Face Text :=
  let damage := AbilityBody.withTarget .anyDamageTarget fun target => [.damageTarget target 3]
  {(instant "Puncture Blast" .red 2 1 damage) with abilities := [.text (.spell damage), .keyword .wither]}

private def cloudfinRaptor : Face Text :=
  {Decks.creature "Cloudfin Raptor" .blue 0 1 0 1 ["Bird","Mutant"] with
    abilities := [.keyword .flying,Ability.evolve]}

private def mindeyeDrake : Face Text :=
  let mill := AbilityBody.withTarget .player fun player => [.withMilled (.target player) (.constant 5) .nothing]
  {Decks.creature "Mindeye Drake" .blue 4 1 2 5 ["Drake"] with
    abilities := [.keyword .flying,.text (.triggered .selfDies mill)]}

private def spikewheelAcrobat : Face Text :=
  {Decks.creature "Spikewheel Acrobat" .red 3 1 5 2 ["Human","Rogue"] with
    abilities := [Ability.spectacle {mana.generic := 2,mana.exact := [.colored .red]}]}

private def auntiesSnitch : Face Text :=
  let matching := ObjectFilter.either (.subtype (.classified .creature "Goblin")) (.subtype (.classified .creature "Rogue"))
  let damage := Trigger.damage
    {dealer := .matching (.both (.hasType .creature) matching) .controller,
      recipient := .player .everyone, combat := some true} .byPair
  let graveyard := ObjectFilter.either (.inZone (.graveyard .one)) (.inZone (.graveyard .two))
  {Decks.creature "Auntie's Snitch" .black 2 1 3 1 ["Goblin","Rogue"] with abilities := [
    .combatRestriction (.cannotBlock .any),
    Ability.prowl {mana.generic := 1,mana.exact := [.colored .black]},
    .text (.scoped (.only [.graveyard]) (.triggered damage
      {instructions := [.chooseBetween .controller (.returnToHand .source) .nothing]}
      (some (.matches .source graveyard))))]}

private def bloodmarkMentor : Face Text :=
  {Decks.creature "Bloodmark Mentor" .red 1 1 1 1 ["Goblin","Warrior"] with abilities := [
    .continuous {
      selector := .both (.hasType .creature) (.hasColor .red),
      controllers := .controller,change := .keyword .firstStrike}]}

private def goblinWarchief : Face Text :=
  let goblin := ObjectFilter.subtype (.classified .creature "Goblin")
  {Decks.creature "Goblin Warchief" .red 1 2 2 2 ["Goblin","Warrior"] with abilities := [
    costRule {objects := goblin,change := .reduce (.single (.generic 1))},
    .continuous {selector := goblin,controllers := .controller,change := .keyword .haste}]}

private def tyrantOfValakut : Face Text :=
  let burn := AbilityBody.withTarget .anyDamageTarget fun target => [.damageTarget target 3]
  let surged := RuleCondition.atLeast (.objectQuantity .source (.ifUsedAlternative .surge (.fixed 1))) (.constant 1)
  {Decks.creature "Tyrant of Valakut" .red 5 2 5 4 ["Dragon"] with abilities := [
    .keyword .flying,Ability.surge {mana.generic := 3,mana.exact := [.colored .red,.colored .red]},
    .text (.triggered .selfEnters burn (some surged))]}

private def party (n : Nat) : List (Ability Text) :=
  [.combatRestriction (.minimumAttackers n), .combatRestriction (.minimumBlockers n)]

private def loyalty (delta : Int) (body : AbilityBody) : Ability Text :=
  .text (.activated { loyalty := some delta } body)

private def copyControlled (mana : Nat) (filter : StackFilter) (choose : Bool) : Ability Text :=
  .text (.activated {mana := {generic := mana}, tapSource := true}
    (AbilityBody.withTarget (.stackObject (.both filter (.controlledBy .controller)))
      fun subject => [.copyStackObject subject choose]))

private def jace (name : String) (generic initial : Nat) (abilities : List (Ability Text)) : Face Text where
  name
  types := [.planeswalker]
  supertypes := [.legendary]
  subtypes := [.classified .planeswalker "Jace"]
  colors := [.blue]
  cost := some { generic, exact := [.colored .blue, .colored .blue] }
  startingLoyalty := initial
  abilities

def trapRunnerAbility : AbilityText :=
  .activated {tapSource := true} (AbilityBody.withTarget (.attackingCreature (some .unblocked)) fun t =>
    [.becomeBlocked (.object t)]) (.combat .afterBlockers)

private def destroyCreatureOrPlaneswalker : AbilityBody :=
  AbilityBody.withTarget (.object (.both (.inZone .battlefield)
    (.either (.hasType .creature) (.hasType .planeswalker)))) fun permanent => [.destroyTarget permanent]

private def skullsporeDouble : AbilityText :=
  .activated {mana := {generic := 2}, tapSource := true} (AbilityBody.withTarget creatureSlot fun creature =>
    [.multiplyStats (.target creature) [.power] 2 .untilEndOfTurn])

private def treeExchange : AbilityText :=
  .activated {tapSource := true} (AbilityBody.withTarget (.relativePlayer .opponents) fun p =>
    [.exchange (.values (.life (.target p)) (.stat .source .toughness))])

private def jaceArchitectPlus : AbilityText :=
  .activated {loyalty := some 1} {instructions := [
    .delay (.attacks {player := .opponents}) (.until .yourNextTurn) []
      (.untilEndOfTurn (.one .eventSubject) (.stats ⟨-1,0⟩))]}

private def vivienDistribute : AbilityText :=
  .activated {loyalty := some 1} (AbilityBody.withDivision (.upTo 2)
    (.objects (.object (.both (.inZone .battlefield) (.hasType .creature)))) (.constant 2) fun group =>
      [.distribute (.counters .plusOne) group, .untilEndOfTurn (.dividedObjects group) (.keyword .trample)])

/-- Only the first loyalty ability is used in the imported division fixtures. -/
private def vivienRanger : Face Text where
  name := "Vivien, Arkbow Ranger"
  types := [.planeswalker]
  supertypes := [.legendary]
  subtypes := [.classified .planeswalker "Vivien"]
  colors := [.green]
  cost := some {generic := 1, exact := List.replicate 3 (.colored .green)}
  startingLoyalty := 4
  abilities := [.text vivienDistribute]

private def firebrandDamage : AbilityText :=
  .activated {tapSource := true, zoneCosts := [.source .sacrifice]}
    (AbilityBody.withTarget .anyDamageTarget fun t => [.damageTarget t 1])

private def feastOfTheVictoriousDead : Face Text where
  name := "Feast of the Victorious Dead"
  types := [.enchantment]
  colors := [.white,.black]
  cost := some {exact := [.colored .white, .colored .black]}
  abilities := [.text (.triggered (.begins .controller (.step .endStep))
    {instructions := [.withNumber .creatureDeathsThisTurn (.sequence
      (.adjustLife .controller .gain (.bound .boundNumber))
      (.divideAmong .controller (.exact (.bound .boundNumber)) none (some (.controlled (.hasType .creature)))
        (.distribute (.counters .plusOne) .boundDivision)))]}
    (some (.atLeast .creatureDeathsThisTurn (.constant 1))))]

private def impelledGiantAbility : AbilityText :=
  let tap : TapGroupCost := {
    objects := .both (.hasColor .red) (.hasType .creature)
    otherThanSource := true
    count := .exactly 1 }
  .activated {tapGroup := some tap} {instructions := [
    .continuous .source (.adjustStats (.plus (.powerOf (.mentioned (.tappedForCost 0)))) (.plus (.constant 0)))
      [] .untilEndOfTurn]}

private def goliathScavenge : AbilityText :=
  .scavenge {generic := 4, exact := [.colored .green,.colored .green]}

private def embalmersTools : Face Text :=
  let graveyards := ObjectFilter.either (.inZone (.graveyard .one)) (.inZone (.graveyard .two))
  let zombie : TapGroupCost := {objects := .subtype (.classified .creature "Zombie"), count := .exactly 1}
  let reduction : CostRule := {
    subject := .activatedAbility
    players := .controller
    objects := .both graveyards (.hasType .creature)
    change := .reduce (.single (.generic 1)) }
  {name := "Embalmer's Tools", types := [.artifact], cost := some {generic := 2}, abilities := [
    costRule reduction,
    .text (.activated {tapGroup := some zombie} (AbilityBody.withTarget .player fun p =>
      [.millCards (.target p) 1]))]}

private def regenerateSelf : AbilityText :=
  .activated {mana := {exact := [.colored .black]}} {instructions := [.regeneration .source]}

private def midnightCrusaderShuttle : Face Text :=
  let defender := SinglePlayer.defendingPlayerOf (.source : ObjectOperand [])
  let creatures := ObjectSelection.controlledBy defender (.hasType .creature)
  let sacrifice := Instruction.bindSelection creatures (.chooseOne defender) fun chosen =>
    .sacrifice chosen (.defendingPlayerOf .source)
  let borrow := Instruction.withSelection creatures (.chooseOne .controller)
    (.bindObject (.gainControl (.onlyMember .boundObjects) .untilEndOfTurn) fun gained =>
      .sequence (.tapObjects (.one gained)) (.assignAttacker gained (.player (.defendingPlayerOf .source))))
  {name := "Midnight Crusader Shuttle", types := [.artifact], subtypes := [.classified .artifact "Vehicle"],
   cost := some {generic := 4}, stats := some ⟨3,4⟩, abilities := [.crew 2,
     .text (.triggered (.attacks {creature := .thisObject}) {instructions := [.chooseBetween defender sacrifice borrow]})]}

private def sundialAbility : AbilityText :=
  .activated {mana := {generic := 1}, tapSource := true} {instructions := [.endEarly .turn]}
    (.duringTurn .controller)

private def copyControlledSpell : AbilityText :=
  .activated {mana.generic := 1, tapSource := true, zoneCosts := [.source .sacrifice]}
    (AbilityBody.withTarget (.stackObject (.both (.spell .any) (.controlledBy .controller))) fun spell =>
      [.copyStackObject spell true])

private def invasionOfVryn : Face Text :=
  let discard := Instruction.bindSelection (.hands .controller) (.chooseOne .controller) Instruction.discardCards
  {name := "Invasion of Vryn", types := [.battle], subtypes := [.classified .battle "Siege"],
   startingDefense := 4, cost := some {generic := 3, exact := [.colored .blue]},
   abilities := [.text (.triggered .selfEnters {instructions := [.drawCards .controller 3, discard]})]}

private def overloadedMageRing : Face Text :=
  {name := "Overloaded Mage-Ring", types := [.artifact], colorIndicator := [.blue], abilities := [.text copyControlledSpell]}

def defendersOfHumanity : Face Text :=
  let price : PrintedManaCost := {generic := 2, exact := [.colored .white], symbols := [.variable]}
  let warrior : TokenSpec := {
    subtypes := [.classified .creature "Astartes",.classified .creature "Warrior"],
    colors := [.white], stats := some ⟨2,2⟩, keywords := [.vigilance]}
  let create : AbilityBody := {instructions := [.createTokensBy .controller warrior .announcedX]}
  {name := "Defenders of Humanity", types := [.enchantment], colors := [.white], cost := some price,
   abilities := [.text (.triggered .selfEnters create),
     .text (.activated {mana := price, zoneCosts := [.source (.exileFrom .battlefield)]} create
       (.provided (.duringTurn .controller) (.controlsAtMost 0 (.hasType .creature))))]}

/-- The upstream fixtures identify activations by a prefix of the printed rules text. -/
private def soulmenderAbility : AbilityText :=
  .activated {tapSource := true} {instructions := [.changeLife .controller 1]}

private def reveredElderShield : AbilityText :=
  .activated {mana.generic := 1} {instructions := [.createDamageShield (.one .source) 1 .untilEndOfTurn]}

private def reveredElder : Face Text :=
  {Decks.creature "Revered Elder" .white 2 1 1 2 ["Human","Cleric"] with abilities := [.text reveredElderShield]}

private def desertSandstorm : Face Text :=
  {instant "Desert Sandstorm" .red 2 1 {instructions := [.damageEach (.permanents (.hasType .creature)) (.constant 1)]}
    with types := [.sorcery]}

def fixtureActivations : List (String × AbilityText) :=
  [("{1}, {T}, Sacrifice {this}: Copy target spell you control.", copyControlledSpell),
   ("{3}", grifterConnive),
   ("{1}: Prevent the next 1 damage that would be dealt to ", reveredElderShield),
   ("{T}: You gain 1 life", soulmenderAbility), ("{1}, {T}: End the turn", sundialAbility), ("{B}: Regenerate", regenerateSelf), ("{T}: Target unblocked attacking creature becomes blocked", trapRunnerAbility), ("+1: Distribute", vivienDistribute),
   ("+1: Until your next turn", jaceArchitectPlus), ("{2}, {T}: Double", skullsporeDouble), ("{T}: Exchange", treeExchange),
   ("Scavenge", match goliathScavenge with | .scoped _ text => text | text => text),
   ("{T}, Sacrifice", firebrandDamage), ("Tap an untapped red creature you control other than", impelledGiantAbility)]

def urborgRule : ContinuousRule where
  selector := .hasType .land
  change := .landTypes (.add [.basic .swamp])

def moonRule : ContinuousRule where
  selector := .both (.hasType .land) (.neg (.hasSupertype .basic))
  change := .landTypes (.setBasic .mountain)

private def otherGoblins : ContinuousRule where
  selector := .both (.hasType .creature) (.subtype (.classified .creature "Goblin"))
  controllers := .controller
  otherThanSource := true
  change := .stats ⟨1,1⟩
  additional := [.keyword .haste]

private def wonderRule : ContinuousRule where
  sourceScope := .only [.graveyard]
  condition := some (.existsObject (.both (.inZone .battlefield) (.subtype .island)) (some .controller))
  selector := .hasType .creature
  controllers := .controller
  change := .keyword .flying

private def otherColors : List Mana := [.colored .blue, .colored .black, .colored .red, .colored .green]

private def returnToHand (object : ObjectOperand []) : AbilityBody :=
  {instructions := [.withResult (.move object .ownersHand) .nothing]}

def angelicDestiny : Face Text :=
  {name := "Angelic Destiny", types := [.enchantment], subtypes := [.classified .enchantment "Aura"],
   colors := [.white], cost := some {generic := 2,exact := [.colored .white,.colored .white]},
   abilities := [.enchant (.permanent (.hasType .creature)),
     .continuous {
       selector := .hasType .creature, onBearer := true,
       change := .typeLine [.addSubtypes [.classified .creature "Angel"]],
       additional := [.stats ⟨4,4⟩, .keyword .flying, .keyword .firstStrike]},
     .text (.triggered (.attachedPermanentLeaves (.hasType .creature) (some .graveyard))
       (returnToHand (.enchantingAura .source)))]}

def demonicVigor : Face Text :=
  {name := "Demonic Vigor", types := [.enchantment], subtypes := [.classified .enchantment "Aura"],
   colors := [.black], cost := some {exact := [.colored .black]},
   abilities := [.enchant (.permanent (.hasType .creature)), .bearerBonus .any ⟨1,1⟩,
     .text (.triggered (.attachedPermanentLeaves (.hasType .creature) (some .graveyard))
       (returnToHand .eventArrival))]}

private def wurmcoilToken (keyword : Keyword) : TokenSpec :=
  {types := [.artifact,.creature], subtypes := [.classified .creature "Phyrexian",.classified .creature "Wurm"],
   stats := some ⟨3,3⟩, keywords := [keyword]}

def divineVisitation : Face Text :=
  {name := "Divine Visitation", types := [.enchantment], colors := [.white],
   cost := some {generic := 3, exact := [.colored .white,.colored .white]},
   abilities := [.text (.staticRules {tokenReplacements := [{
     matching := .hasType .creature, change := .substitute [{
       subtypes := [.classified .creature "Angel"], colors := [.white], stats := some ⟨4,4⟩,
       keywords := [.flying,.vigilance]}]}]})]}

def anointedProcession : Face Text :=
  {name := "Anointed Procession", types := [.enchantment], colors := [.white],
   cost := some {generic := 3, exact := [.colored .white]},
   abilities := [.text (.staticRules {tokenReplacements := [{change := .copies 2}]})]}

def dragonFodder : Face Text :=
  {instant "Dragon Fodder" .red 1 1 {instructions := [.createTokens .controller
    {subtypes := [.classified .creature "Goblin"], colors := [.red], stats := some ⟨1,1⟩} 2]} with types := [.sorcery]}

/-- Ghostly Prison and Propaganda impose the same cost per attacker directed
at their controller. A planeswalker that player controls is a different defender. -/
def taxedPlayer (name : String) (color : Color) : Face Text :=
  {name, types := [.enchantment], colors := [color], cost := some {generic := 2, exact := [.colored color]},
   abilities := [.combatCost {scope := .attack .any (.player .controller), price := {mana := {generic := 2}}}]}

private def nornsAnnex : Face Text :=
  let symbol := ManaSymbol.phyrexian .white
  let tax := fun defender => Ability.combatCost (α := Text)
    {scope := .attack .any defender, price := {mana.symbols := [symbol]}}
  {name := "Norn's Annex", types := [.artifact], colors := [.white],
   cost := some {generic := 3, symbols := [symbol,symbol]},
   abilities := [tax (.player .controller), tax (.permanent (.matching (.hasType .planeswalker) .controller))]}

private def belenonKnight : TokenSpec :=
  {subtypes := [.classified .creature "Knight"], colors := [.white,.blue], stats := some ⟨2,2⟩, keywords := [.vigilance]}

def invasionOfBelenon : Face Text :=
  {name := "Invasion of Belenon", types := [.battle], subtypes := [.classified .battle "Siege"], startingDefense := 5,
   cost := some {generic := 2, exact := [.colored .white]}, abilities := [.text (.triggered .selfEnters
     {instructions := [.createTokens .controller belenonKnight 1]})]}

def belenonWarAnthem : Face Text :=
  {name := "Belenon War Anthem", types := [.enchantment], colorIndicator := [.white],
   abilities := [.continuous {selector := .hasType .creature, controllers := .controller, change := .stats ⟨1,1⟩}]}

private def otherworldlyJourney : Face Text :=
  let body := AbilityBody.withTarget creatureSlot fun target =>
    [.withResult (.exile (.object target))
      (.delay (.begins .everyone (.step .endStep)) .once []
        (.putOnBattlefield (.result .boundObject) (.ownerOf (.result .boundObject))
          (counters := [.plusOne])))]
  {instant "Otherworldly Journey" .white 1 1 body with subtypes := [.classified .spell "Arcane"]}

private def gainLifeWhen (event : Trigger) (amount : Nat) : Ability Text :=
  .text (.triggered event {instructions := [.adjustLife .controller .gain (.constant amount)]})

private def bat : TokenSpec where
  subtypes := [.classified .creature "Bat"]
  colors := [.black]
  stats := some ⟨1,1⟩
  keywords := [.flying]

private def takeFromOpponentsHand
    (take : ∀ {slots : List TargetSlot}, ObjectOperand slots → Instruction slots) :=
  AbilityBody.withTarget (.relativePlayer .opponents) fun player =>
    [.withRevealed (.target player) (.hands (.target player)) fun _ =>
      .withSelection (.cardsIn .hand (.target (player.weaken .objectsResult)) (.neg (.hasType .land))) (.chooseOne .controller)
        (take (.onlyMember .boundObjects))]

/-- CR 607.2a. The two printed abilities of Mesmeric Fiend share a link. -/
private def exileFromOpponentsHand (link : AbilityLink) : List (Ability Text) :=
  let take := takeFromOpponentsHand (fun object => .exileForLink object)
  [.linked link (.triggered .selfEnters take),
   .linked link (.triggered (.selfLeaves none .any) {instructions := [.returnToHand (.linkedObjects .exile)]})]

private def memoryPlunder : Face Text :=
  let spellCard := ObjectFilter.both .isCard (.either (.hasType .instant) (.hasType .sorcery))
  {name := "Memory Plunder", types := [.instant], colors := [.blue,.black],
   cost := some {symbols := List.replicate 4 (.hybrid (.unit (.colored .blue)) (.unit (.colored .black)))},
   abilities := [.text (.spell (AbilityBody.withTarget (.inPrivateZone .graveyard .opponents spellCard) fun card =>
     [.offerCardPlay .controller (.object card) (.cast .front) .withoutManaCost]))]}

def reset : Face Text :=
  {name := "Reset", types := [.instant], colors := [.blue], cost := some {exact := [.colored .blue,.colored .blue]},
   abilities := [.text (.staticRules {prohibitions := [.cast (.both .sameObject (.neg (.afterUpkeep .opponents)))]}),
     .text (.spell {instructions := [.untapObjects (.controlled (.hasType .land))]})]}

private def catalogFirst : List (Face Text) :=
  [defendersOfHumanity, {name := "Tundra", types := [.land], subtypes := [.plains,.island]},
   invasionOfVryn, overloadedMageRing,
   memoryPlunder,
   reset,
   {name := "Paradox Haze", types := [.enchantment], subtypes := [.classified .enchantment "Aura"], colors := [.blue],
    cost := some {generic := 2, exact := [.colored .blue]}, abilities := [.enchant (.player .everyone),
      .text (.triggered (.attachedPlayerEvent (.numberedUpkeep 1))
        {instructions := [.addBeginningSteps .triggeringPlayer .afterCurrent [.upkeep]]})]},
   {Decks.creature "Verdant Force" .green 5 3 7 7 ["Elemental"] with
    abilities := [.text (.triggered (.begins .everyone (.step .upkeep)) {instructions := [.createTokens .controller
      {name := "Saproling Token", subtypes := [.classified .creature "Saproling"], colors := [.green], stats := some ⟨1,1⟩} 1]})]},
   {name := "Obeka, Splitter of Seconds", types := [.creature], supertypes := [.legendary],
    subtypes := [.classified .creature "Ogre", .classified .creature "Warlock"],
    colors := [.blue,.black,.red], cost := some {generic := 1, exact := [.colored .blue,.colored .black,.colored .red]},
    stats := some ⟨2,5⟩, abilities := [.keyword .menace,
      .text (.triggered (.damage {dealer := .thisObject, recipient := .player .everyone, combat := some true} .byRecipient)
        {instructions := [.addStepsAfterPhase .controller .upkeep .eventAmount]})]},
   {name := "Fountain of Renewal", types := [.artifact], cost := some {generic := 1},
    abilities := [gainLifeWhen (.begins .controller (.step .upkeep)) 1,
      .text (.activated {mana.generic := 3, zoneCosts := [.source .sacrifice]} {instructions := [.drawCards .controller 1]})]},
   {Decks.creature "Soulmender" .white 0 1 1 1 ["Human","Cleric"] with abilities := [.text soulmenderAbility]},
   {name := "Eater of Days", types := [.artifact,.creature], subtypes := [.classified .creature "Leviathan"],
    cost := some {generic := 4}, stats := some ⟨9,8⟩, abilities := [.keyword .flying, .keyword .trample,
      .text (.triggered .selfEnters {instructions := [.skipTurns .controller (.constant 2)]})]},
   -- The pinned turn fixture observes the Shrine's charge trigger. Its
   -- tap-and-sacrifice mana ability is outside the replay catalogue's coverage.
   {name := "Shrine of Boundless Growth", types := [.artifact], cost := some {generic := 3},
    abilities := [.text (.triggered (.either (.begins .controller (.step .upkeep)) (.casts .controller (.hasColor .green)))
      {instructions := [.putCounters .source (.named "charge") 1]})]},
   {instant "Divination" .blue 2 1 {instructions := [.drawCards .controller 2]} with types := [.sorcery]},
   instant "Time Stop" .blue 4 2 {instructions := [.endEarly .turn]},
   {name := "Sundial of the Infinite", types := [.artifact], cost := some {generic := 2},
    abilities := [.text sundialAbility]},
   instant "Disenchant" .white 1 1 (AbilityBody.withTarget (.object (.both (.inZone .battlefield)
     (.either (.hasType .artifact) (.hasType .enchantment)))) fun permanent => [.destroyTarget permanent]),
   {name := "Dryad Militant", types := [.creature], subtypes := [.classified .creature "Dryad", .classified .creature "Soldier"],
     colors := [.green,.white], cost := some {symbols := [.hybrid (.unit (.colored .green)) (.unit (.colored .white))]},
     stats := some ⟨2,1⟩, abilities := [.exileInsteadOfGraveyard {object := .both .isCard (.either (.hasType .instant) (.hasType .sorcery))}]},
   {name := "Terminate", types := [.instant], colors := [.black,.red], cost := some {exact := [.colored .black,.colored .red]},
    abilities := [.text (.spell (AbilityBody.withTarget creatureSlot fun target => [.destroyTarget target false]))]},
   {Decks.creature "Brain Maggot" .black 1 1 1 1 ["Insect"] with
     types := [.enchantment,.creature], abilities := [.text (.triggered .selfEnters (takeFromOpponentsHand (fun object => .exileUntilLeaves object .source)))]},
   {Decks.creature "Banisher Priest" .white 1 2 2 2 ["Human","Cleric"] with
     abilities := [.text (.triggered .selfEnters (AbilityBody.withTarget
       (.controlledObject .opponents (.both (.inZone .battlefield) (.hasType .creature))) fun target =>
       [.exileUntilLeaves (.object target) .source]))]},
   {Decks.creature "Wonder" .blue 3 1 2 2 ["Incarnation"] with abilities := [.keyword .flying,.continuous wonderRule]},
   {name := "Demolish", types := [.sorcery], cost := some {generic := 3, exact := [.colored .red]},
    abilities := [.text (.spell (AbilityBody.withTarget (.permanent (.either (.hasType .artifact) (.hasType .land)))
      fun target => [.destroyTarget target]))]},
   {name := "Ghostfire", types := [.instant], cost := some {generic := 2, exact := [.colored .red]},
    abilities := [.defines (.colors (.exactly [])), .text (.spell (AbilityBody.withTarget .anyDamageTarget fun target => [.damageTarget target 3]))]},
   {name := "Dragon's Claw", types := [.artifact], cost := some {generic := 2},
    abilities := [.text (.triggered (.casts .everyone (.hasColor .red))
      {instructions := [.chooseBetween .controller (.changeLife .controller 1) .nothing]})]},
   {Decks.creature "Game-Trail Changeling" .green 3 2 4 4 ["Shapeshifter"] with
     abilities := [.keyword .changeling, .keyword .trample]},
   {name := "Nameless Inversion", types := [.kindred,.instant], subtypes := [.classified .creature "Shapeshifter"],
    cost := some {generic := 1, exact := [.colored .black]}, abilities := [.keyword .changeling,
      .text (.spell (AbilityBody.withTarget creatureSlot fun target =>
        [.continuousEffect (.target target) (.typeLine [.setSubtypes .creature []]) [.stats ⟨3,-3⟩] .untilEndOfTurn]))]},
   {Decks.creature "Goblin Chieftain" .red 1 2 2 2 ["Goblin"] with
      abilities := [.keyword .haste, .continuous otherGoblins]},
   {Decks.creature "Mesmeric Fiend" .black 1 1 1 1 ["Nightmare","Horror"] with
      abilities := exileFromOpponentsHand ⟨"Mesmeric Fiend",none⟩},
   {name := "Tidehollow Sculler", types := [.artifact,.creature], subtypes := [.classified .creature "Zombie"],
    stats := some ⟨2,2⟩, cost := some {exact := [.colored .white,.colored .black]},
    abilities := exileFromOpponentsHand ⟨"Tidehollow Sculler",none⟩},
   {Decks.creature "Bloodflow Connoisseur" .black 2 1 1 1 ["Vampire"] with
      abilities := [.text (.activated {zoneCosts := [.choose .sacrifice (.hasType .creature)]}
        {instructions := [.putCounters .source .plusOne 1]})]},
   { name := "Time Warp", types := [.sorcery], colors := [.blue],
     cost := some {generic := 3, exact := [.colored .blue,.colored .blue]},
     abilities := [.text (.spell (AbilityBody.withTarget .player fun p => [.extraTurns (.target p) 1]))] },
   {Decks.creature "Serra Avenger" .white 0 2 3 3 ["Angel"] with
    abilities := [.keyword .flying, .keyword .vigilance, .text (.staticRules {prohibitions := [.cast (.both .sameObject (.duringFirstOwnTurns 3))]})]},
   {instant "Mana Vapors" .blue 1 1 (AbilityBody.withTarget .player fun p =>
     [.nextUntap (.target p) ⟨.hasType .land, .atMost 0⟩]) with types := [.sorcery]},
   {instant "Misstep" .blue 1 1 (AbilityBody.withTarget .player fun p =>
     [.nextUntap (.target p) ⟨.hasType .creature, .atMost 0⟩]) with types := [.sorcery]},
   {instant "Exhaustion" .blue 2 1 (AbilityBody.withTarget (.relativePlayer .opponents) fun p =>
     [.nextUntap (.target p) ⟨.either (.hasType .land) (.hasType .creature), .atMost 0⟩]) with types := [.sorcery]},
   {Decks.creature "Reassembling Skeleton" .black 1 1 1 1 ["Skeleton", "Warrior"] with
    abilities := [.text (.activated {mana := {generic := 1, exact := [.colored .black]}}
      {instructions := [.returnSourceToBattlefield .graveyard true]})]},
   embalmersTools, {Decks.creature "Deadbridge Goliath" .green 2 2 5 5 ["Insect"] with abilities := [.text goliathScavenge]},
   voidWinnower, blaze, otherworldlyJourney, vivienRanger, feastOfTheVictoriousDead, nornsAnnex,
   {Decks.creature "Brindle Boar" .green 2 1 2 2 ["Boar"] with
    abilities := [.text (.activated {zoneCosts := [.source .sacrifice]} {instructions := [.changeLife .controller 4]})]},
   {Decks.creature "Impelled Giant" .red 4 2 3 3 ["Giant","Warrior"] with
    abilities := [.keyword .trample,.text impelledGiantAbility]},
   Decks.creature "Hurloon Minotaur" .red 1 2 2 3 ["Minotaur"],
   {Decks.creature "Fanatical Firebrand" .red 0 1 1 1 ["Goblin","Pirate"] with
    abilities := [.keyword .haste, .text firebrandDamage]},
   {instant "Morbid Plunder" .black 1 2 (AbilityBody.withTarget
      (.objectGroup (.upTo 2) (.inPrivateZone .graveyard .controller (.hasType .creature))) fun cards =>
        [.returnToHand (.bound cards)]) with types := [.sorcery]},
   {name := "Bojuka Bog", types := [.land], abilities := [entersTapped .always, .tapForMana (.colored .black),
     .text (.triggered .selfEnters (AbilityBody.withTarget .player fun p =>
       [.exileObjects (.cardsIn .graveyard (.target p))]))]},
   {Decks.creature "Willow Geist" .green 0 1 1 1 ["Treefolk","Spirit"] with
     abilities := [.keyword .trample, .text (.triggered (.leavesGraveyard {owner := .controller, grouping := .oneOrMore})
       {instructions := [.putCounters .source .plusOne 1]}),
       .text (.triggered .selfDies {instructions := [.adjustLife .controller .gain (.powerOf .source)]})]},
   {name := "Desecrated Tomb", types := [.artifact], cost := some {generic := 3},
    abilities := [.text (.triggered (.leavesGraveyard {owner := .controller, card := .hasType .creature, grouping := .oneOrMore})
      {instructions := [.createTokens .controller bat 1]})]},
   {instant "Glimpse of Nature" .green 0 1 {instructions := [
     .delay (.casts .controller (.hasType .creature)) .thisTurn [] (.drawCards .controller 1)]}
     with types := [.sorcery]},
   Decks.creature "Benalish Knight" .white 2 1 2 2 ["Human","Knight"] [.flash,.firstStrike],
   {name := "Panharmonicon", types := [.artifact], cost := some {generic := 4},
    abilities := [.text (.staticRules {additionalTriggers := [{
      abilitiesOf := .inZone .battlefield, controllers := .controller,
      cause := some (.enters (.either (.hasType .artifact) (.hasType .creature)))}]})]},
   {Decks.creature "Soul Warden" .white 0 1 1 1 ["Human","Cleric"] with
    abilities := [gainLifeWhen (.otherObject (.enters (.hasType .creature))) 1]},
   {Decks.creature "Devout Monk" .white 0 1 1 1 ["Human","Monk","Cleric"] with
    abilities := [gainLifeWhen .selfEnters 1]},
   {name := "Radiant Fountain", types := [.land],
    abilities := [.tapForMana .colorless, gainLifeWhen .selfEnters 2]},
   {name := "Jayemdae Tome", types := [.artifact], cost := some {generic := 4},
    abilities := [.text (.activated {mana.generic := 4, tapSource := true}
      {instructions := [.drawCards .controller 1]})]},
   blizzardSpecter, subtleStrike, preordain, curate, wildgrowthWalker, merfolkBranchwalker, nicanzil,
   hypnoticGrifter, ledgerShredder, azog, darksteelSentinel,
   voltCharge, battlegrowth, grimAffliction, steadyProgress, sporebackTroll, contagionEngine,
   arcboundBruiser, arcboundHybrid, punctureBlast, cloudfinRaptor, mindeyeDrake,
   spikewheelAcrobat, auntiesSnitch, bloodmarkMentor, goblinWarchief, tyrantOfValakut,
   Decks.creature "Alaborn Trooper" .white 2 1 2 3 ["Human","Soldier"],
   Decks.creature "Barbtooth Wurm" .green 5 1 6 4 ["Wurm"],
   Decks.creature "Canopy Gorger" .green 4 2 6 5 ["Wurm"],
   Decks.creature "Devilthorn Fox" .white 1 1 3 1 ["Fox"], firemindsForesight, windshaperPlanetar, widespreadPanic, untamedWilds, avenMindcensor,
   {Decks.creature "Khenra Eternal" .black 1 1 2 2 ["Zombie","Jackal","Warrior"] with abilities := [.keyword (.afflict 1)]},
   {name := "Juggernaut", types := [.artifact,.creature], subtypes := [.classified .creature "Juggernaut"],
    cost := some {generic := 4}, stats := some ⟨5,3⟩, abilities := [.combatRequirement (.attack .thisObject),
      .combatRestriction (.cannotBeBlockedBy (.subtype (.classified .creature "Wall")))]},
   {name := "Wall of Tanglecord", types := [.artifact,.creature], subtypes := [.classified .creature "Wall"],
    cost := some {generic := 2}, stats := some ⟨0,6⟩, abilities := [.keyword .defender,
      .text (.activated {mana := {exact := [.colored .green]}} {instructions := [.untilEndOfTurn .source (.keyword .reach)]})]},
   {Decks.creature "Palace Guard" .white 2 1 1 4 ["Human","Soldier"] with abilities := [.blockAllowance .anyNumber]},
   {name := "Noble Stand", types := [.enchantment], colors := [.white], cost := some {generic := 4, exact := [.colored .white]},
    abilities := [.text (.triggered (.blocking {kinds := [.blocks], creature := .matching .any .controller})
      {instructions := [.adjustLife .controller .gain (.constant 2)]})]},
   {Decks.creature "Prized Unicorn" .green 3 1 2 2 ["Unicorn"] with
    abilities := [.combatRequirement (.block .any .thisObject)]},
   Decks.creature "Bog Wraith" .black 3 1 3 3 ["Wraith"] [.landwalk (.hasSubtype .swamp)],
   {instant "Joraga Invocation" .green 4 2 {instructions := [
      .requireCombatThisTurn (.controlled (.hasType .creature)) (.beBlocked .thisObject),
      .untilEndOfTurn (.controlled (.hasType .creature)) (.stats ⟨3,3⟩)]} with types := [.sorcery]},
   {Decks.creature "Trap Runner" .white 2 2 2 3 ["Human","Soldier"] with abilities := [.text trapRunnerAbility]},
   {Decks.creature "Slither Blade" .blue 0 1 1 2 ["Snake","Rogue"] with abilities := [.combatRestriction .cannotBeBlocked]},
   Decks.creature "Somberwald Dryad" .green 1 1 2 2 ["Dryad"] [.landwalk (.hasSubtype .forest)],
   Decks.creature "Yavimaya Wurm" .green 4 2 6 4 ["Wurm"] [.trample],
   {Decks.creature "Somberwald Alpha" .green 3 1 3 2 ["Wolf"] with abilities := [
     .text (.triggered (.blocking {kinds := [.becomesBlocked], creature := .matching .any .controller})
       {instructions := [.untilEndOfTurn (.one .eventSubject) (.stats ⟨1,1⟩)]}),
     .text (.activated {mana := {generic := 1, exact := [.colored .green]}}
       (AbilityBody.withTarget (.controlledObject .controller (.both (.inZone .battlefield) (.hasType .creature)))
         fun t => [.untilEndOfTurn (.target t) (.keyword .trample)]))]},
   Decks.creature "Strangleroot Geist" .green 0 2 2 1 ["Spirit"] [.haste,.undying],
   instant "Cower in Fear" .black 1 2 {instructions := [
     .untilEndOfTurn (.relativePermanents .opponents (.hasType .creature)) (.stats ⟨-1,-1⟩)]},
   {name := "Kitchen Finks", types := [.creature], subtypes := [.classified .creature "Ouphe"],
    colors := [.green,.white], cost := some {generic := 1, symbols := List.replicate 2 (.hybrid (.unit (.colored .green)) (.unit (.colored .white)))}, stats := some ⟨3,2⟩,
    abilities := [.text (.triggered .selfEnters {instructions := [.adjustLife .controller .gain (.constant 2)]}),.keyword .persist]},
   {name := "Wurmcoil Engine", types := [.artifact,.creature], cost := some {generic := 6},
    subtypes := [.classified .creature "Phyrexian",.classified .creature "Wurm"], stats := some ⟨6,6⟩,
    abilities := [.keyword .deathtouch,.keyword .lifelink,.text (.triggered .selfDies {instructions := [
      .createTokenGroup .controller [wurmcoilToken .deathtouch,wurmcoilToken .lifelink]]})]},
   invasionOfBelenon, {name := "Plateau", types := [.land], subtypes := [.mountain,.plains]},
   {name := "Confiscate", types := [.enchantment], subtypes := [.classified .enchantment "Aura"],
    cost := some {generic := 4, exact := [.colored .blue,.colored .blue]},
    abilities := [.enchant (.permanent .any),.continuous {selector := .any, change := .gainControl, onBearer := true}]},
   instant "Explosive Impact" .red 5 1 (AbilityBody.withTarget .anyDamageTarget fun t => [.damageTarget t 5]),
   angelicDestiny,demonicVigor,
   Decks.creature "Dryad Sophisticate" .green 1 1 2 1 ["Dryad"] [.landwalk (.neg (.hasSupertype .basic))],
   instant "Disfigure" .black 0 1 (AbilityBody.withTarget creatureSlot fun target =>
     [.untilEndOfTurn (.target target) (.stats ⟨-2,-2⟩)]),
   instant "Last Gasp" .black 1 1 (AbilityBody.withTarget creatureSlot fun target =>
     [.untilEndOfTurn (.target target) (.stats ⟨-3,-3⟩)]),
   {Decks.creature "Drudge Skeletons" .black 1 1 1 1 ["Skeleton"] with abilities := [.text regenerateSelf]},
   {name := "Liliana's Caress", types := [.enchantment], colors := [.black],
    cost := some {generic := 1, exact := [.colored .black]},
    abilities := [.text (.triggered (.discards .opponents) {instructions := [
      .adjustLife (.one .triggeringPlayer) .lose (.constant 2)]})]},
   {instant "Coercion" .black 2 1 (AbilityBody.withTarget (.relativePlayer .opponents) fun p =>
     [.withRevealed (.target p) (.cardsIn .hand (.target p)) fun _ =>
       .discardOne (.target (p.weaken .objectsResult)) (some .controller)]) with
    types := [.sorcery]},
   instant "Terror" .black 1 1 (AbilityBody.withTarget
     (.permanent (.both (.hasType .creature) (.neg (.either (.hasType .artifact) (.hasColor .black)))))
     fun t => [.destroyTarget t false]),
   instant "Necrobite" .black 2 1 (AbilityBody.withTarget creatureSlot fun t =>
     [.untilEndOfTurn (.target t) (.keyword .deathtouch), .regeneration (.target t)]),
   instant "Undying Evil" .black 0 1 (AbilityBody.withTarget creatureSlot fun target =>
     [.untilEndOfTurn (.target target) (.keyword .undying)]),
   taxedPlayer "Ghostly Prison" .white, taxedPlayer "Propaganda" .blue,
   divineVisitation,anointedProcession,dragonFodder,cloudshift,holyStrength,daybreakCoronet,instant "Demystify" .white 0 1
    (AbilityBody.withTarget (.permanent (.hasType .enchantment)) fun t => [.destroyTarget t]),
   ghostfireBlade,alphaMyr,primalClay,tarmogoyf,
   {Decks.creature "Master Thief" .blue 2 2 2 2 ["Human","Rogue"] with abilities := [
     .text (.triggered .selfEnters (AbilityBody.withTarget (.permanent (.hasType .artifact)) fun t =>
       [.continuousEffect (.target t) .gainControl [] (.asLongAs (.source (.inZone .battlefield) (some .controller)))]))]},
   {name := "Accorder's Shield", types := [.artifact], subtypes := [.classified .artifact "Equipment"],
    cost := some {}, abilities := [.bearerBonus (.hasType .creature) ⟨0,3⟩,
      .bearerGrants (.hasType .creature) (.keyword .vigilance),.attachmentActivation (.equip .any) {mana.generic := 3}]},
   {name := "Clear a Path", types := [.sorcery], cost := some {exact := [.colored .red]},
    abilities := [.text (.spell (AbilityBody.withTarget (.permanent (.both (.hasType .creature) (.hasKeyword .defender)))
      fun target => [.destroyTarget target]))]}]

private def catalogRest : List (Face Text) :=
  [forest, Decks.plains, basic "Island" .island, basic "Swamp" .swamp, basic "Mountain" .mountain,
   {name := "Meddling Mage", types := [.creature], subtypes := [.classified .creature "Human",.classified .creature "Wizard"],
    cost := some {exact := [.colored .white,.colored .blue]}, stats := some ⟨2,2⟩,
    abilities := [.linked ⟨"Meddling Mage",none⟩ (.staticRules {chooseNameAsEnters := some (.neg (.hasType .land))}),
      .linked ⟨"Meddling Mage",none⟩ (.staticRules {prohibitions := [.cast .namedBySource]})]},
   {name := "Isamaru, Hound of Konda", types := [.creature], supertypes := [.legendary], subtypes := [.classified .creature "Dog"],
    stats := some ⟨2,2⟩, cost := some {exact := [.colored .white]}},
   {instant "Counsel of the Soratami" .blue 2 1 {instructions := [.drawCards .controller 2]} with types := [.sorcery]},
   {instant "Brilliant Plan" .blue 4 1 {instructions := [.drawCards .controller 3]} with types := [.sorcery]},
   {name := "Disciplined Duelist", types := [.creature], colors := [.white,.blue,.green],
    subtypes := [.classified .creature "Human",.classified .creature "Citizen"], stats := some ⟨2,1⟩,
    cost := some {exact := [.colored .green,.colored .white,.colored .blue]},
    abilities := [.keyword .doubleStrike,.text (.staticRules {entersWith := [⟨.shield,1,.controller⟩]})]},
   Decks.creature "Hill Giant" .red 3 1 3 3 ["Giant"],
   {name := "Bone Splinters", types := [.sorcery], colors := [.black], cost := some {exact := [.colored .black]},
    abilities := [costRule {onlySelf := true, change := .additionalZone .sacrifice (.hasType .creature)},
      .text (.spell (AbilityBody.withTarget creatureSlot fun t => [.destroyTarget t]))]},
   {Decks.creature "Blood Artist" .black 1 1 0 1 ["Vampire"] with
    abilities := [.text (.triggered (.dies (.hasType .creature)) (AbilityBody.withTarget .player fun p =>
      [.adjustLife (.target p) .lose (.constant 1), .adjustLife .controller .gain (.constant 1)]))]},
   instant "Murder" .black 1 2 (AbilityBody.withTarget creatureSlot fun t => [.destroyTarget t]),
   instant "Quick Study" .blue 2 1 {instructions := [.drawCards .controller 2]},
   instant "Jace's Ingenuity" .blue 3 2 {instructions := [.drawCards .controller 3]},
   platinumAngel, laboratoryManiac,
   {name := "Thought Reflection", types := [.enchantment], colors := [.blue],
    cost := some {generic := 4, exact := List.replicate 3 (.colored .blue)},
    abilities := [.text (.staticRules {drawReplacements := [{instead := [.draw [.drawer] 2]}]})]},
   {Decks.creature "Spirit of the Labyrinth" .white 1 1 3 1 ["Spirit"] with
    types := [.enchantment,.creature], abilities := [.text (.staticRules {drawLimits := [(.everyone,1)]})]},
   {Decks.creature "Blood Scrivener" .black 1 1 2 1 ["Zombie","Wizard"] with
    abilities := [.text (.staticRules {drawReplacements := [
      {when_ := .emptyHand, instead := [.draw [.drawer] 2,.loseLife .drawer 1]}]})]},
   {Decks.creature "Alms Collector" .white 3 1 3 4 ["Cat","Cleric"] with
    abilities := [.keyword .flash,.text (.staticRules {drawReplacements := [
      {affects := .opponents, event := .multiple 2, instead := [.draw [.controller,.drawer] 1]}]})]},
   {name := "Helm of Awakening", types := [.artifact], cost := some {generic := 2},
    abilities := [costRule {change := .reduce (.single (.generic 1))}]},
   {Decks.creature "Thalia, Guardian of Thraben" .white 1 1 2 1 ["Human","Soldier"] [.firstStrike] with
    supertypes := [.legendary], abilities := [.keyword .firstStrike,
      costRule {objects := .neg (.hasType .creature), change := .increase {generic := 1}}]},
   {name := "Trinisphere", types := [.artifact], cost := some {generic := 3},
    abilities := [costRule {sourceCondition := .neg .tapped, change := .minimumMana 3}]},
   {name := "Arcane Melee", types := [.enchantment], cost := some {generic := 4, exact := [.colored .blue]},
    abilities := [costRule {objects := .either (.hasType .instant) (.hasType .sorcery), change := .reduce (.single (.generic 2))}]},
   {name := "Flow of Ideas", types := [.sorcery], cost := some {generic := 5, exact := [.colored .blue]},
    abilities := [.text (.spell {instructions := [.drawCardsBy .controller (.countControlled .controller (.subtype .island))]})]},
   {name := "Mana Flare", types := [.enchantment], cost := some {generic := 2, exact := [.colored .red]},
    abilities := [.text (.triggered (.tappedForMana .everyone (.hasType .land))
      {instructions := [.addTappedManaType]})]},
   {Decks.creature "Vedalken Mastermind" .blue 0 2 1 2 ["Vedalken","Wizard"] with abilities := [
     .text (.activated {mana := {exact := [.colored .blue]}, tapSource := true}
       (AbilityBody.withTarget (.controlledObject .controller (.inZone .battlefield)) fun t =>
         [.returnToHand (.target t)]))]},
   {name := "Manabarbs", types := [.enchantment], cost := some {generic := 3, exact := [.colored .red]},
    abilities := [.text (.triggered (.tappedForMana .everyone (.hasType .land))
      {instructions := [.damagePlayer .triggeringPlayer 1]})]},
   Decks.creature "Lightning Elemental" .red 3 1 4 1 ["Elemental"] [.haste],
   {Decks.creature "Ball Lightning" .red 0 3 6 1 ["Elemental"] [.trample,.haste] with abilities :=
     [.keyword .trample,.keyword .haste,.text (.triggered (.begins .everyone (.step .endStep))
       {instructions := [.sacrifice .source]})]},
   instant "Mana Leak" .blue 1 1 (AbilityBody.withTarget (.stackObject (.spell .any)) fun spell =>
     [.unlessPays (.stackController spell) (.resources {mana.generic := 3}) (.counterStackObject spell)]),
   panglacialWurm, drannithMagistrate,
   {name := "Crucible of Worlds", types := [.artifact], cost := some {generic := 3},
    abilities := [.text (.staticRules {playLandsFrom := [{zone := .ofActor .graveyard}]})]},
   {Decks.creature "Azusa, Lost but Seeking" .green 2 1 1 2 ["Human","Monk"] with
    supertypes := [.legendary], abilities := [.text (.staticRules {additionalLandPlays := 2})]},
   Decks.creature "Balduvian Bears" .green 1 1 2 2 ["Bear"],
   { Decks.creature "Griselbrand" .black 4 4 7 7 ["Demon"] [.flying, .lifelink] with
     supertypes := [.legendary], abilities := [.keyword .flying, .keyword .lifelink,
       .text (.activated {life := 7} {instructions := [.drawCards .controller 7]})] },
   -- The Nexus activation and the ordinary targeted casting of Fangs are exercised by the fixtures.
   {name := "The Skullspore Nexus", types := [.artifact], supertypes := [.legendary], colors := [.green],
    cost := some {generic := 6, exact := [.colored .green,.colored .green]}, abilities := [.text skullsporeDouble]},
   {name := "Fangs of Kalonia", types := [.sorcery], colors := [.green],
    cost := some {generic := 1, exact := [.colored .green]},
    abilities := [.text (.spell (AbilityBody.withTarget (.controlledObject .controller
      (.both (.inZone .battlefield) (.hasType .creature))) fun creature =>
      [.withCountersPlaced (.target creature) .plusOne (.constant 1)
        (.doubleCounters (.permanents (.bound .boundObjects)) .plusOne)]))]},
   {name := "Gratuitous Violence", types := [.enchantment], colors := [.red],
    cost := some {generic := 2, exact := List.replicate 3 (.colored .red)},
    abilities := [.text (.staticRules {damageMultipliers := [⟨.controlledByThisController,2,.hasType .creature⟩]})]},
   {Decks.creature "Elvish Visionary" .green 1 1 1 1 ["Elf","Shaman"] with
    abilities := [.text (.triggered .selfEnters {instructions := [.drawCards .controller 1]})]},
   { name := "Fiery Emancipation", types := [.enchantment], colors := [.red],
     cost := some {generic := 3, exact := List.replicate 3 (.colored .red)},
     abilities := [.text (.staticRules {damageMultipliers := [{sources := .controlledByThisController, factor := 3}]})] },
   instant "Flame Spill" .red 2 1 (AbilityBody.withTarget creatureSlot fun target =>
     [.dealDamage ⟨.source,.target target.asDamage,.constant 4⟩ [] (some (.player (.controllerOf target)))]),
   {name := "Darksteel Myr", types := [.artifact,.creature], subtypes := [.classified .creature "Myr"], cost := some {generic := 3},
     stats := some ⟨0,1⟩, abilities := [.keyword .indestructible]},
   Decks.creature "Typhoid Rats" .black 0 1 1 1 ["Rat"] [.deathtouch],
   {Decks.creature "Archangel of Thune" .white 3 2 3 4 ["Angel"] with abilities := [
     .keyword .flying, .keyword .lifelink, .text (.triggered (.gainsLife .controller) {
       instructions := [.putCounters (.controlled (.hasType .creature)) .plusOne 1]})]},
   Decks.creature "Pillarfield Ox" .white 3 1 2 4 ["Ox"],
   instant "Safe Passage" .white 2 1 {instructions := [
     .createDamageRule ⟨.prevent,{recipient := .player .controller}⟩ .untilEndOfTurn,
     .createDamageRule ⟨.prevent,{recipient := .permanent (.matching (.hasType .creature) .controller)}⟩ .untilEndOfTurn]},
   {instant "Ethereal Haze" .white 0 1 {instructions := [
     .createDamageRule ⟨.prevent,{dealer := .matching (.hasType .creature)}⟩ .untilEndOfTurn]} with subtypes := [.classified .spell "Arcane"]},
   instant "Lightning Bolt" .red 0 1 (AbilityBody.withTarget .anyDamageTarget fun target => [.damageTarget target 3]),
   instant "Shock" .red 0 1 (AbilityBody.withTarget .anyDamageTarget fun target => [.damageTarget target 2]),
   { name := "Lithoform Engine", types := [.artifact], supertypes := [.legendary], cost := some {generic := 4},
     abilities := [copyControlled 2 (.either .activated .triggered) true,
       copyControlled 3 (.spell (.either (.hasType .instant) (.hasType .sorcery))) true,
       copyControlled 4 .permanentSpell false] },
   { Decks.creature "Prodigal Pyromancer" .red 2 1 1 1 ["Human","Wizard"] with abilities := [
       .text (.activated {tapSource := true} (AbilityBody.withTarget .anyDamageTarget fun t => [.damageTarget t 1]))] },
   {Decks.creature "Llanowar Elves" .green 0 1 1 1 ["Elf","Druid"] with abilities := [.tapForMana (.colored .green)]},
   midnightCrusaderShuttle,
   {name := "Stampede Surfer", types := [.creature], subtypes := [.classified .creature "Human", .classified .creature "Warrior"],
    cost := some {generic := 3, symbols := List.replicate 2 (.hybrid (.unit (.colored .red)) (.unit (.colored .green)))},
    stats := some ⟨4,4⟩, abilities := [.keyword .haste, .text (.triggered (.attacks {creature := .thisObject})
      {instructions := [.createAttackingTokens .controller
        {subtypes := [.classified .creature "Boar"], colors := [.green], stats := some ⟨2,2⟩}
        1 (.player (.opponentOf .controller)) true]})]},
   {Decks.creature "Yeva, Nature's Herald" .green 2 2 4 4 ["Elf","Shaman"] with
     supertypes := [.legendary], abilities := [.keyword .flash, .text (.staticRules {castAsThoughFlash := [
       .both (.controlledByActor .source) (.proposedSpell (.both (.hasColor .green) (.hasType .creature)))]})]},
   {name := "Urborg, Tomb of Yawgmoth", types := [.land], supertypes := [.legendary], abilities := [.continuous urborgRule]},
   {name := "Blood Moon", types := [.enchantment], colors := [.red], cost := some {generic := 2, exact := [.colored .red]},
    abilities := [.continuous moonRule]},
   {Decks.creature "Magus of the Moon" .red 2 1 2 2 ["Human","Wizard"] with abilities := [.continuous moonRule]},
   {name := "Chromatic Lantern", types := [.artifact], cost := some {generic := 3}, abilities := [
     .continuous {selector := .hasType .land, change := .tapForMana (.colored .white) otherColors, controllers := .controller},
     .tapForMana (.colored .white) otherColors]},
   {name := "Canopy Vista", types := [.land], subtypes := [.forest,.plains], abilities := [
     entersTapped (.controlsAtMost 1 (.both (.hasType .land) (.hasSupertype .basic)))]},
   instant "Unsummon" .blue 0 1 (AbilityBody.withTarget creatureSlot fun t => [.returnToHand (.target t)]),
   {instant "Switcheroo" .blue 4 1 (AbilityBody.withDifferentTargets creatureSlot creatureSlot fun a b =>
     [.exchange (.control (.object a) (.object b))]) with types := [.sorcery]},
   {Decks.creature "Tree of Perdition" .black 3 1 0 13 ["Plant"] with
     abilities := [.keyword .defender, .text treeExchange]},
   {instant "Act of Treason" .red 2 1 (AbilityBody.withTarget creatureSlot fun t => [
     .untilEndOfTurn (.target t) .gainControl, .untapObjects (.target t),
     .untilEndOfTurn (.target t) (.keyword .haste)]) with types := [.sorcery]},
   instant "Animate Land" .green 0 1 (AbilityBody.withTarget (.permanent (.hasType .land)) fun t => [
     .untilEndOfTurn (.target t) (.typeLine [.addTypes [.creature]]) [.setStats ⟨3,3⟩]]),
   instant "Ovinize" .blue 1 1 (AbilityBody.withTarget creatureSlot fun t => [
     .untilEndOfTurn (.target t) .removeAbilities [.setStats ⟨0,1⟩]]),
   instant "Turn to Frog" .blue 1 1 (AbilityBody.withTarget creatureSlot fun t => [
     .untilEndOfTurn (.target t) (.typeLine [.setSubtypes .creature [.classified .creature "Frog"]])
       [.setColors [.blue],.removeAbilities,.setStats ⟨1,1⟩]]),
   instant "Public Execution" .black 5 1 (AbilityBody.withTarget
     (.controlledObject .opponents (.both (.inZone .battlefield) (.hasType .creature))) fun t =>
       [.withPlayer (.controllerOf t) fun p => .sequence (.destroyTarget t)
         (.untilEndOfTurn (.controlledBy (.specified p) (.hasType .creature) (some t)) (.stats ⟨-2,0⟩))]),
   {name := "Chalice of the Void", types := [.artifact], cost := some {symbols := [.variable,.variable]},
     abilities := [.text (.staticRules {entersWith := [⟨.named "charge",.announcedX,.controller⟩]}),
       .text (.triggered (.castsEqual .everyone .manaValue (.counters (.named "charge")))
         {instructions := [.counterSpellObject .triggeringSpell]})]},
   {name := "Mental Misstep", types := [.instant], cost := some {symbols := [.phyrexian .blue]},
     abilities := [.text (.spell (AbilityBody.withTarget (.stackObject (.spell (.manaValue 1)))
       fun spell => [.counterStackObject spell]))]},
   instant "Memory Lapse" .blue 1 1 (AbilityBody.withTarget (.stackObject (.spell .any)) fun spell =>
     [.counterStackObject spell .ownersLibrary]),
   instant "Dissipate" .blue 1 2 (AbilityBody.withTarget (.stackObject (.spell .any)) fun spell =>
     [.counterStackObject spell .exile]),
   instant "Counterspell" .blue 0 2 (AbilityBody.withTarget (.stackObject (.spell .any)) fun spell => [.counterStackObject spell]),
   instant "Twincast" .blue 0 2 (AbilityBody.withTarget (.object (.both (.inZone .stack)
     (.either (.hasType .instant) (.hasType .sorcery)))) fun spell => [.copySpell spell true]),
   instant "Cancel" .blue 1 2 (AbilityBody.withTarget (.object (.inZone .stack)) fun spell => [.counterTargetSpell spell]),
   instant "Finishing Blow" .black 4 1 destroyCreatureOrPlaneswalker,
   {name := "Dreadbore", types := [.sorcery], colors := [.black,.red],
    cost := some {exact := [.colored .black,.colored .red]}, abilities := [.text (.spell destroyCreatureOrPlaneswalker)]},
   instant "Kindled Fury" .red 0 1 (AbilityBody.withTarget creatureSlot fun creature =>
     [.untilEndOfTurn (.target creature) (.stats ⟨1,0⟩) [.keyword .firstStrike]]),
   { instant "Crash Through" .red 0 1 {instructions := [.untilEndOfTurn (.controlled (.hasType .creature)) (.keyword .trample),
       .drawCards .controller 1]} with types := [.sorcery] },
   { instant "Basri's Solidarity" .white 1 1 {instructions := [.putCounters (.controlled (.hasType .creature)) .plusOne 1]}
       with types := [.sorcery] },
   instant "Burn Bright" .red 2 1 {instructions := [.untilEndOfTurn (.controlled (.hasType .creature)) (.stats ⟨2,0⟩)]},
   Decks.creature "Child of Night" .black 1 1 2 1 ["Vampire"] [.lifelink],
   { Decks.creature "Ageless Entity" .green 3 2 4 4 ["Elemental"] with
     abilities := [.text (.triggered (.gainsLife .controller) { instructions := [.putCountersBy .source .plusOne .eventAmount] })] },
   { instant "Dosan's Oldest Chant" .green 4 1 {instructions := [.changeLife .controller 6, .drawCards .controller 1]}
       with types := [.sorcery] },
   Decks.creature "Tine Shrike" .white 3 1 2 1 ["Phyrexian", "Bird"] [.flying, .infect],
   Decks.creature "Scryb Sprites" .green 0 1 1 1 ["Faerie"] [.flying],
   { name := "Exquisite Blood", types := [.enchantment], colors := [.black], cost := some {generic := 4, exact := [.colored .black]},
     abilities := [.text (.triggered (.losesLife .opponents) {instructions := [.adjustLife .controller .gain .eventAmount]})] },
   { name := "Memnite", types := [.artifact, .creature], subtypes := [.classified .creature "Construct"], stats := some ⟨1,1⟩, cost := some {} },
   Decks.creature "Raging Goblin" .red 0 1 1 1 ["Goblin", "Berserker"] [.haste],
   { Decks.creature "Deathbloom Thallid" .black 2 1 3 2 ["Fungus"] with
     abilities := [.text (.triggered .selfDies { instructions := [.createTokens .controller
       { name := "Saproling Token", subtypes := [.classified .creature "Saproling"], colors := [.green], stats := some ⟨1,1⟩ } 1] })] },
   { name := "Necromaster Dragon", types := [.creature], subtypes := [.classified .creature "Dragon"],
     colors := [.blue,.black], stats := some ⟨4,4⟩, cost := some {generic := 3, exact := [.colored .blue,.colored .black]},
     abilities := [.keyword .flying, .text (.triggered
       (.damage {dealer := .thisObject, recipient := .player .everyone, combat := some true} .byRecipient)
       {instructions := [.ifPaysMana .controller {generic := 2} (.sequence
         (.createTokens .controller {subtypes := [.classified .creature "Zombie"], colors := [.black], stats := some ⟨2,2⟩} 1)
         (.millCards (.opponentsOf .controller) 2)) .nothing]})] },
   Decks.creature "Goblin Piker" .red 1 1 2 1 ["Goblin", "Warrior"],
   Decks.creature "Anaba Bodyguard" .red 3 1 2 3 ["Minotaur"] [.firstStrike],
   Decks.creature "Dragon's Eye Sentry" .white 0 1 1 3 ["Human", "Monk"] [.defender, .firstStrike],
   { Decks.creature "Mogg Flunkies" .red 1 1 3 3 ["Goblin"] with abilities := party 2 },
   { Decks.creature "Ember Beast" .red 2 1 3 4 ["Beast"] with abilities := party 2 },
   { Decks.creature "Orcish Conscripts" .red 0 1 2 2 ["Orc"] with abilities := party 3 },
   { Decks.creature "Hunted Ghoul" .black 0 1 1 2 ["Zombie"] with
     abilities := [.combatRestriction (.cannotBlock (.subtype (.classified .creature "Human")))] },
   jace "Jace, Architect of Thought" 2 4 [.text jaceArchitectPlus],
   jace "Jace Beleren" 1 3 [loyalty 2 {instructions := [.drawCards .eachPlayer 1]},
     loyalty (-1) (AbilityBody.withTarget .player fun p => [.drawCards (.target p) 1]),
     loyalty (-10) (AbilityBody.withTarget .player fun p => [.millCards (.target p) 20])],
   jace "Jace, Memory Adept" 3 4 [
     loyalty 1 (AbilityBody.withTarget .player fun p => [.drawCards .controller 1, .millCards (.target p) 1]),
     loyalty 0 (AbilityBody.withTarget .player fun p => [.millCards (.target p) 10]),
     loyalty (-7) (AbilityBody.withTarget .anyNumberOfPlayers fun ps => [.drawCards (.group ps) 20])],
   dual "Razorverge Thicket" .green .white (.controlsAtLeast 3 (.hasType .land)),
   dual "Blackcleave Cliffs" .black .red (.controlsAtLeast 3 (.hasType .land)),
   dual "Deathcap Glade" .black .green (.controlsAtMost 1 (.hasType .land)),
   { name := "Forgotten Sentinel", types := [.artifact, .creature], subtypes := [.classified .creature "Golem"],
     stats := some ⟨4, 3⟩, cost := some {generic := 4}, abilities := [entersTapped .always] }] ++
  Decks.greenSpells ++ Decks.whiteSpells

def catalog := catalogFirst ++ catalogRest ++
  [lavaSpike,torrentOfStone,riteOfBelzenlok,belzenlokDemon,flicker,boomerang,barbaraWright,reveredElder,desertSandstorm,
    harmsWay,magmaPhoenix,wildSlash,lavaBurst,serraAngel,birdsOfParadise,runedHalo,
    orderOfTheStars,flickeringWard,apostlesBlessing,reanimate,
    instant "Seismic Shudder" .red 1 1 {instructions := [
      .damageEach (.permanents (.both (.hasType .creature) (.neg (.hasKeyword .flying)))) (.constant 1)]},
    instant "Titanic Growth" .green 1 1
      (AbilityBody.withTarget creatureSlot fun target => [.untilEndOfTurn (.target target) (.stats ⟨4,4⟩)]),
    Decks.creature "Aegis Turtle" .blue 0 1 0 5 ["Turtle"]]

/-- Oracle characteristics consulted by the pinned ChooseCardNameCharacteristicsTest.
The registered nonmodal pair also supplies both faces for a transformed cast. -/
def replayBook : Rulebook Text := {Cards.book with oracleCards := catalog ++ Cards.book.oracleCards, oracleCardFaces := [
  ⟨.transformingDoubleFaced, invasionOfVryn, overloadedMageRing⟩,
  ⟨.transformingDoubleFaced, invasionOfBelenon, belenonWarAnthem⟩,
  ⟨.doubleFaced, {name := "Westvale Abbey", types := [.land]},
    {name := "Ormendahl, Profane Prince", types := [.creature], supertypes := [.legendary],
     subtypes := [.classified .creature "Demon"], colorIndicator := [.black], stats := some ⟨9,7⟩}⟩,
  ⟨.adventure, {name := "Ishgard, the Holy See", types := [.land], subtypes := [.classified .land "Town"]},
    {name := "Faith & Grief", types := [.sorcery], subtypes := [.classified .spell "Adventure"],
     cost := some {exact := [.colored .white,.colored .white], generic := 3}}⟩]}

end Qedh.Tests.XMage
