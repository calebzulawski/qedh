import Qedh.Legality
import Qedh.Rules.CR611Effects

namespace Qedh.Cards

inductive Text | duringOwnSearch | opponentsCastFromHand | growth
  deriving Repr, DecidableEq

/-- The searching window denotes the open search, before any cards are found. -/
def duringOwnSearch : StaticRules where
  castPermissions := [{condition := .both .sameObject (.inZone .spell .actorsLibrary), timing := .duringOwnSearch}]

theorem duringOwnSearch_iff (v : Situation α) (source spell : Object α) (proposed : ProposedSpell α) :
    duringOwnSearch.grantsCast v source spell proposed = true ↔ source.ref = spell.ref ∧
      spell.zone = .library v.actor ∧ v.game.window = .searching v.actor v.actor ∧ v.game.searchIncludes spell.ref = true := by
  simp [duringOwnSearch, StaticRules.grantsCast, CastPermission.availableFrom, PlayRuleScope.admits,
    CastCondition.requiresThisCard, CastCondition.specifiesOrigin, CastCondition.test, CastTiming.allowsWith, CastTiming.allows, ZoneExpr.eval, and_assoc]

def opponentsCastFromHand : StaticRules where
  prohibitions := [.cast (.both (.inZone .source (.fixed .battlefield))
    (.both (.neg (.controlledByActor .source)) (.neg (.inZone .spell .actorsHand))))]

def voidWinnower : Face Text where
  name := "Void Winnower"
  types := [.creature]
  subtypes := [.classified .creature "Eldrazi"]
  cost := some {generic := 9}
  stats := some ⟨11, 9⟩
  abilities := [
    .text (.staticRules {prohibitions := [.cast (.both (.neg (.controlledByActor .source)) (.proposedSpell .evenManaValue))]}),
    .combatRestriction (.forbidBlocks (.matching .evenManaValue .opponents))]

def blaze : Face Text where
  name := "Blaze"
  types := [.sorcery]
  colors := [.red]
  cost := some {exact := [.colored .red], symbols := [.variable]}
  abilities := [.text (.spell (AbilityBody.withTarget .anyDamageTarget fun target =>
    [.dealDamage ⟨.source, .target target, .announcedX⟩]))]

def creatureSlot : TargetSlot := .permanent (.hasType .creature)

def growthEffect (target : Ref) (timestamp : Nat) : Effect α :=
  modifyUntilEndOfTurn target ⟨3, 3⟩ timestamp

def growthBody : AbilityBody := AbilityBody.withTarget creatureSlot fun creature =>
  [.untilEndOfTurn (.target creature) (.stats ⟨3, 3⟩)]

/-- The creature is the spell's target. The card found in exile is a local result. -/
def cloudshift : Face Text where
  name := "Cloudshift"
  types := [.instant]
  colors := [.white]
  cost := some {exact := [.colored .white]}
  abilities := [.text (.spell (AbilityBody.withTarget
    (.controlledObject .controller (.both (.inZone .battlefield) (.hasType .creature))) fun creature =>
      [.bindObject (.exile (.object creature)) fun exiled => .putOnBattlefield exiled .controller]))]

def forest : Face Text where
  name := "Forest"
  types := [.land]
  supertypes := [.basic]
  subtypes := [.forest]

/-- CR 207.5. Each registered copy carries the owner's two deck-construction choices. -/
def crypticSpires : Face Text where
  name := "Cryptic Spires"
  types := [.land]
  abilities := [.circleColors 2, .text (.staticRules {entersTappedIf := [.always]}), .tapForCircledColors]

def alphaMyr : Face Text where
  name := "Alpha Myr"
  types := [.artifact,.creature]
  subtypes := [.classified .creature "Myr"]
  cost := some {generic := 2}
  stats := some ⟨2,1⟩

def ghostfireBlade : Face Text where
  name := "Ghostfire Blade"
  types := [.artifact]
  subtypes := [.classified .artifact "Equipment"]
  cost := some {generic := 1}
  abilities := [.bearerBonus (.hasType .creature) ⟨2,2⟩, .attachmentActivation (.equip .any) {mana.generic := 3},
    .text (.staticRules {costRules := [
      {subject := .equipAbility, onlySelf := true, targeting := some .colorless, change := .reduce (.single (.generic 2))}]})]

def holyStrength : Face Text where
  name := "Holy Strength"
  types := [.enchantment]
  subtypes := [.classified .enchantment "Aura"]
  cost := some {exact := [.colored .white]}
  abilities := [.enchant (.permanent (.hasType .creature)), .bearerBonus (.hasType .creature) ⟨1,2⟩]

def daybreakCoronet : Face Text where
  name := "Daybreak Coronet"
  types := [.enchantment]
  subtypes := [.classified .enchantment "Aura"]
  cost := some {exact := [.colored .white,.colored .white]}
  abilities := [.enchant (.permanent (.hasType .creature) (otherAttachment := some (.subtype (.classified .enchantment "Aura")))),
    .bearerBonus (.hasType .creature) ⟨3,3⟩] ++ [Keyword.firstStrike,.vigilance,.lifelink].map
      (fun k => .bearerGrants (.hasType .creature) (.keyword k))

def primalClay : Face Text where
  name := "Primal Clay"
  types := [.artifact,.creature]
  subtypes := [.classified .creature "Shapeshifter"]
  cost := some {generic := 4}
  starred := [.power,.toughness]
  abilities := [.chooseEntryForm {stats := ⟨3,3⟩} {stats := ⟨2,2⟩,keywords := [.flying]}
    [{stats := ⟨1,6⟩,subtypes := [.classified .creature "Wall"],keywords := [.defender]}]]

def tarmogoyf : Face Text :=
  let types := CharacteristicExpr.count .graveyard .all .isCard .distinctCardTypes
  {name := "Tarmogoyf",types := [.creature], subtypes := [.classified .creature "Lhurgoyf"],
   cost := some {generic := 1, exact := [.colored .green]}, stats := some ⟨0,1⟩,
   starred := [.power,.toughness], abilities := [.defineStats ⟨some types,some (.add types (.constant 1))⟩]}

/-- Printed example under CR 208.2a. -/
def lostOrderOfJarkeld : Face Text :=
  let bonus := CharacteristicExpr.count .battlefield (.controlledBy .chosen) (.hasType .creature)
  {name := "Lost Order of Jarkeld",types := [.creature], subtypes := [.classified .creature "Human",.classified .creature "Knight"],
   cost := some {generic := 2, exact := [.colored .white,.colored .white]}, stats := some ⟨1,1⟩,
   starred := [.power,.toughness], abilities := [.chooseOpponentAsEnters,.defineStats (.both (.add (.constant 1) bonus))]}

def grizzlyBears : Face Text where
  name := "Grizzly Bears"
  types := [.creature]
  subtypes := [.classified .creature "Bear"]
  colors := [.green]
  cost := some { generic := 1, exact := [.colored .green] }
  stats := some ⟨2, 2⟩

def panglacialWurm : Face Text where
  name := "Panglacial Wurm"
  types := [.creature]
  subtypes := [.classified .creature "Wurm"]
  colors := [.green]
  cost := some { generic := 5, exact := [.colored .green, .colored .green] }
  stats := some ⟨9, 5⟩
  abilities := [.keyword .trample, .named .duringOwnSearch]

def drannithMagistrate : Face Text where
  name := "Drannith Magistrate"
  types := [.creature]
  subtypes := [.classified .creature "Human", .classified .creature "Wizard"]
  colors := [.white]
  cost := some { generic := 1, exact := [.colored .white] }
  stats := some ⟨1, 3⟩
  abilities := [.named .opponentsCastFromHand]

def giantGrowth : Face Text where
  name := "Giant Growth"
  types := [.instant]
  colors := [.green]
  cost := some { exact := [.colored .green] }
  abilities := [.named .growth]

/-- Guildpact, Yore-Tiller Nephilim. The controller chooses the returned
creature's defender as it enters, independently of this creature's defender. -/
def yoreTillerNephilim : Face Text where
  name := "Yore-Tiller Nephilim"
  types := [.creature]
  subtypes := [.classified .creature "Nephilim"]
  colors := [.white,.blue,.black,.red]
  cost := some {exact := [.colored .white,.colored .blue,.colored .black,.colored .red]}
  stats := some ⟨2,2⟩
  abilities := [.text (.triggered (.attacks {creature := .thisObject})
    (AbilityBody.withTarget (.inPrivateZone .graveyard .controller (.both .isCard (.hasType .creature))) fun creature =>
      [.putAttacking (.object creature) .controller .choose true]))]

/-- Windshaper Planetar. CR 508.7 supplies all reselection semantics, including
the individual choice for each attacking creature. -/
def windshaperPlanetar : Face Text :=
  {name := "Windshaper Planetar", types := [.creature], subtypes := [.classified .creature "Angel"],
   cost := some {generic := 4, exact := [.colored .white]}, stats := some ⟨4,4⟩,
   abilities := [.keyword .flash, .keyword .flying, .text (.triggered (.duringStep .attackers .selfEnters)
     {instructions := [.reselectDefenders .controller (.permanents .any) true]})]}

/-- Flash Foliage uses the ordinary cast prohibition, target slot, token
instruction and draw. The declared target must be attacking the caster. -/
def flashFoliage : Face Text where
  name := "Flash Foliage"
  types := [.instant]
  colors := [.green]
  cost := some {generic := 2, exact := [.colored .green]}
  abilities := [
    .text (.staticRules {prohibitions := [.cast (.both .sameObject (.neg (.combatTime .afterBlockers)))]}),
    .text (.spell (AbilityBody.withTarget (.attackingCreature none (some .controller)) fun attacker =>
      let saproling : TokenSpec := {subtypes := [.classified .creature "Saproling"], colors := [.green], stats := some ⟨1,1⟩}
      [.createBlockingTokens .controller saproling 1 (some (.object attacker)), .drawCards .controller 1]))]

/-- The old opponents are bound before removal. The attacker is chosen
during resolution, after those that qualify have become unblocked. -/
def balduvianWarlordAbility : AbilityText :=
  .activated {tapSource := true} (AbilityBody.withTarget .blockingCreature fun target =>
    let blocker := ObjectOperand.object (target.weaken .objectsResult)
    let afterChoice := ObjectOperand.object ((target.weaken .objectsResult).weaken .objectsResult)
    [.bindSelection (.blockedBy (.object target) true) .all fun former =>
      .sequence (.removeFromCombat (.one blocker)) (.sequence (.becomeUnblocked former)
        (.bindSelection .attacking (.chooseOne .controller) fun opponent =>
          .assignBlocks (.one afterChoice) opponent))]) (.duringStep .blockers)

def balduvianWarlord : Face Text where
  name := "Balduvian Warlord"
  types := [.creature]
  subtypes := [.classified .creature "Human", .classified .creature "Barbarian"]
  colors := [.red]
  cost := some {generic := 3, exact := [.colored .red]}
  stats := some ⟨3,2⟩
  abilities := [.text balduvianWarlordAbility]

/-- Match the shuffler, library owner and cause controller at the event.
The shuffler chooses a card from their hand when the trigger resolves. -/
def widespreadPanic : Face Text where
  name := "Widespread Panic"
  types := [.enchantment]
  colors := [.red]
  cost := some {generic := 2, exact := [.colored .red]}
  abilities := [.text (.triggered (.shuffles .everyone .everyone true true)
    {instructions := [.bindSelection (.cardsIn .hand .triggeringPlayer) (.chooseOne .triggeringPlayer)
      fun chosen => .putInLibrary chosen (.belowTop (.constant 0))]})]

/-- CR 701.23f's printed example restricts what the opponent can inspect.
The rest of a resolving search still refers to the whole library. -/
def avenMindcensor : Face Text where
  name := "Aven Mindcensor"
  types := [.creature]
  subtypes := [.classified .creature "Bird", .classified .creature "Wizard"]
  colors := [.white]
  cost := some {generic := 2, exact := [.colored .white]}
  stats := some ⟨2,1⟩
  abilities := [.keyword .flash,.keyword .flying,.text (.staticRules {librarySearchLimits := [(.opponents,4)]})]

def untamedWilds : Face Text where
  name := "Untamed Wilds"
  types := [.sorcery]
  colors := [.green]
  cost := some {generic := 2, exact := [.colored .green]}
  abilities := [.text (.spell {instructions := [
    .search {quality := .matching (.both (.hasSupertype .basic) (.hasType .land))}
      (.putOnBattlefield (.onlyMember .boundObjects) .controller),
    .shuffleLibrary .controller .controller]})]

/-- CR 701.23h. The printed spell repeats the same instructions for three
mana values before its final shuffle. The resolution rules combine them. -/
def firemindsForesight : Face Text where
  name := "Firemind's Foresight"
  types := [.instant]
  colors := [.blue,.red]
  cost := some {generic := 5,exact := [.colored .blue,.colored .red]}
  abilities := [.text (.spell {instructions := [3,2,1].map (fun value =>
    Instruction.bindSearch {quality := .matching (.both (.hasType .instant) (.manaValue value))} fun found =>
      .withRevealed .controller found fun _ =>
        .withResult (.move (.onlyMember .boundObjects) .ownersHand) .nothing) ++
    [.shuffleLibrary .controller .controller]})]

/-- The Specter's controller chooses the mode. The player it damaged chooses
the permanent or hand card during resolution. Neither mode targets. -/
def blizzardSpecter : Face Text where
  name := "Blizzard Specter"
  types := [.creature]
  supertypes := [.snow]
  subtypes := [.classified .creature "Specter"]
  colors := [.blue,.black]
  cost := some {generic := 2,exact := [.colored .blue,.colored .black]}
  stats := some ⟨2,3⟩
  abilities := [.keyword .flying, .text (.modalTriggered
    (.damage {dealer := .thisObject, recipient := .player .everyone, combat := some true} .byRecipient) {
    first := {body := {instructions := [.withSelection (.controlledBy .triggeringPlayer .any) (.chooseOne .triggeringPlayer)
      (.withResult (.move (.onlyMember .boundObjects) .ownersHand) .nothing)]}}
    second := {body := {instructions := [.discardOne .triggeringPlayer]}}})]

def subtleStrike : Face Text where
  name := "Subtle Strike"
  types := [.instant]
  colors := [.black]
  cost := some {generic := 1,exact := [.colored .black]}
  abilities := [.text (.modalSpell {
    first := {body := AbilityBody.withTarget creatureSlot fun c => [.modifyTargetUntilEndOfTurn c ⟨-1,-1⟩]}
    second := {body := AbilityBody.withTarget creatureSlot fun c => [.putCountersBy (.target c) .plusOne (.constant 1)]}
    limit := .count 1 2})]

def preordain : Face Text where
  name := "Preordain"
  types := [.sorcery]
  colors := [.blue]
  cost := some {exact := [.colored .blue]}
  abilities := [.text (.spell {instructions := [.scry .controller (.constant 2),.drawCards .controller 1]})]

def curate : Face Text where
  name := "Curate"
  types := [.instant]
  colors := [.blue]
  cost := some {generic := 1, exact := [.colored .blue]}
  abilities := [.text (.spell {instructions := [.surveil .controller (.constant 2), .drawCards .controller 1]})]

def book : Rulebook Text where
  entries := [
    (.duringOwnSearch, .staticRules duringOwnSearch),
    (.opponentsCastFromHand, .staticRules opponentsCastFromHand),
    (.growth, .spell growthBody)]
  unique := by decide
  oracleCards := [forest, ghostfireBlade, alphaMyr, holyStrength, daybreakCoronet, primalClay, tarmogoyf, lostOrderOfJarkeld, crypticSpires, grizzlyBears, panglacialWurm, drannithMagistrate, giantGrowth, cloudshift, yoreTillerNephilim, windshaperPlanetar, flashFoliage, balduvianWarlord, widespreadPanic, avenMindcensor, untamedWilds, firemindsForesight, preordain, subtleStrike, blizzardSpecter]

end Qedh.Cards
