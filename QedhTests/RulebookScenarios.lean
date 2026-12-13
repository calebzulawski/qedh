import QedhTests.Scenario
import Qedh.Cards

namespace Qedh.Tests.RulebookScenarios
open Cards
open scoped ScenarioSyntax

private def Alice := Player.one
private def Bob := Player.two

private def creature (name : String) (p t : Int) : Face Text :=
  { name, types := [.creature], stats := some ⟨p, t⟩ }

private def card (face : Face Text) (owner : Player) (place : Place) : Card Text :=
  { printed := face, owner, place }

/- CR 510.1c starts after blockers have been declared. Only the names and combat
characteristics of these cards enter the example. Each proposal below is made
against the same position. -/
private def regrower : Ref := ⟨0, 0⟩
private def spawn : Ref := ⟨1, 0⟩
private def hunter : Ref := ⟨2, 0⟩

private def twoBlockers : State Text where
  cards := [
    { card Oracle.Builtin.cardElvishRegrower Alice (.battlefield Alice) with tapped := true },
    card Oracle.Builtin.cardVampireSpawn Bob (.battlefield Bob),
    card Oracle.Builtin.cardHelpfulHunter Bob (.battlefield Bob)]
  active := Alice
  step := .damage
  window := .turnAction
  attackers := [regrower]
  blocks := [⟨spawn, regrower⟩, ⟨hunter, regrower⟩]

private def regrowerAssigns (amounts : List (Ref × Nat)) : Action :=
  .damage (amounts.map fun (blocker, amount) => ⟨regrower, .object blocker, amount⟩)

def dividingCombatDamage : Scenario Text where
  source := .workedExample "510.1c" 1
  given := twoBlockers
  steps := [
    Then Alice may (regrowerAssigns [(hunter, 4)]),
    Then Alice may (regrowerAssigns [(spawn, 1), (hunter, 3)]),
    Then Alice may (regrowerAssigns [(spawn, 2), (hunter, 2)]),
    Then Alice may (regrowerAssigns [(spawn, 3), (hunter, 1)]),
    Then Alice may (regrowerAssigns [(spawn, 4)])]

/- CR 107.1b, first example. Start with the -5/+0 effect in force on an unblocked
3/4. A zero-cost test instant supplies the later +3/+0 effect. -/
private def attacker : Ref := ⟨0, 0⟩
private def boostInHand : Ref := ⟨1, 0⟩
private def plusThree : Face Text where
  name := "Test boost"
  types := [.instant]
  cost := some {}
  abilities := [.text (.spell {
    targetSlots := [creatureSlot], instructions := [.modifyTargetUntilEndOfTurn (.atIndex 0) ⟨3, 0⟩] })]

private def negativeAttacker : State Text where
  cards := [
    { card (creature "Attacker" 3 4) Alice (.battlefield Alice) with tapped := true },
    card plusThree Alice .hand]
  active := Alice
  step := .damage
  window := .turnAction
  attackers := [attacker]
  effects := [modifyUntilEndOfTurn attacker ⟨-5, 0⟩ 1]
  life := .both 20

def negativePower : Scenario Text where
  source := .workedExample "107.1b" 1
  given := negativeAttacker
  steps := [
    Then object attacker has power (-2) and toughness 4,
    When Alice performs (.damage []),
    Then Bob has life 20,
    When Alice performs (.cast boostInHand [.object attacker]),
    When Alice passes priority,
    When Bob passes priority,
    Then object attacker has power 1 and toughness 4]

/- CR 117.4 has no printed example. Bob has just responded to Alice's creature
spell with Giant Growth targeting a creature already on the battlefield. -/
private def targetCreature : Ref := ⟨0, 0⟩
private def bearsSpell : Ref := ⟨1, 1⟩
private def growthSpell : Ref := ⟨2, 1⟩
private def bearsPermanent : Ref := ⟨1, 2⟩

private def awaitingResponses : State Text where
  cards := [
    card grizzlyBears Bob (.battlefield Bob),
    { card grizzlyBears Alice (.stack Alice) with position := 1, generation := 1 },
    { card giantGrowth Bob (.stack Bob [.object targetCreature]) with generation := 1 }]
  active := Alice
  step := .precombatMain
  window := .priority Bob

def consecutivePasses : Scenario Text where
  source := .rule "117.4"
  given := awaitingResponses
  steps := [
    Then priority belongs to Bob,
    Then Alice cannot .pass,
    When Bob passes priority,
    Then priority belongs to Alice,
    Then the stack is [.spell growthSpell, .spell bearsSpell],
    When Alice passes priority,
    Then the stack is [.spell bearsSpell],
    Then object targetCreature has power 5 and toughness 5,
    Then priority belongs to Alice,
    When Alice passes priority,
    When Bob passes priority,
    Then the stack is [],
    Then object bearsPermanent is in .battlefield,
    Then the turn step is .precombatMain,
    When Alice passes priority,
    When Bob passes priority,
    Then the turn step is .beginCombat]

/-- CR 614.5, first printed example. Each of two permanents doubles the
damage a creature its controller controls would deal. -/
private def doubler : Face Text where
  name := "Damage doubler"
  types := [.enchantment]
  abilities := [.text (.staticRules {damageMultipliers := [{
    sources := .controlledByThisController, factor := 2
    sourceFilter := .both (.inZone .battlefield) (.hasType .creature) }]})]

def twoDoublers : Scenario Text where
  source := .workedExample "614.5" 1
  given := {
    cards := [card grizzlyBears Alice (.battlefield Alice), card doubler Alice (.battlefield Alice),
              card doubler Alice (.battlefield Alice)]
    attackers := [⟨0,0⟩], step := .damage, window := .turnAction }
  steps := [When Alice performs (.damage [⟨⟨0,0⟩, .player Bob, 2⟩]),
    When (Move.chooseDamageReplacement Bob ⟨.multiplier ⟨⟨1,0⟩,0,0⟩,some 0⟩), Then Bob has life 12]

theorem twice_from_each_source : twoDoublers.check book = .passed := by decide
theorem regrower_divides_damage : dividingCombatDamage.check book = .passed := by decide
example : negativePower.check book = .passed := by decide +kernel
example : consecutivePasses.check book = .passed := by decide

end Qedh.Tests.RulebookScenarios
