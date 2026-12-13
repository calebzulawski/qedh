import QedhTests.LibraryInspection
import QedhTests.OracleCatalog
import QedhTests.KeywordActions
import QedhTests.RevealCosts
import QedhTests.ZoneArrivals
import QedhTests.ZoneBatches
import QedhTests.PilesAndNumbers
import QedhTests.Phasing
import QedhTests.AdditionalSteps
import QedhTests.SplitCards
import QedhTests.Rooms
import QedhTests.InsetSpells
import QedhTests.TimeCounters
import QedhTests.UpkeepCosts
import QedhTests.Ward
import QedhTests.Protection
import QedhTests.ColorChoices
import QedhTests.ExistingAttachmentProtection
import QedhTests.Splice
import QedhTests.CardPlay
import QedhTests.Mill
import QedhTests.Casting
import QedhTests.Battles
import QedhTests.CombatDefenders
import QedhTests.ObjectQualities
import QedhTests.Evasion
import QedhTests.Transform
import QedhTests.ActivationRestrictions
import QedhTests.RecoverAndTransfigure
import QedhTests.CombatCosts
import QedhTests.TokenReplacements
import QedhTests.LinkedAbilities
import QedhTests.AuraDepartures
import QedhTests.ZoneTriggers
import QedhTests.Resolution
import QedhTests.ResolutionBoundaries
import QedhTests.Procedures
import QedhTests.CounterAndSacrifice
import QedhTests.GraveyardDepartures
import QedhTests.DelayedTriggers
import QedhTests.ReflexiveTriggers
import QedhTests.ConditionalDurations
import QedhTests.TimedDurations
import QedhTests.EarlyEnd
import QedhTests.ContinuousEffects
import QedhTests.OneShotEffects
import QedhTests.ZoneReplacements
import QedhTests.StaticAbilities
import QedhTests.LayerDependencies
import QedhTests.CombatRequirements
import QedhTests.MultipleBlockers
import QedhTests.BlockDeclarations
import QedhTests.AttackingEntry
import QedhTests.BlockingEntry
import QedhTests.AssignedBlocks
import QedhTests.Library
import QedhTests.Search
import QedhTests.Scry
import QedhTests.Surveil
import QedhTests.Explore
import QedhTests.Connive
import QedhTests.Amass
import QedhTests.Proliferate
import QedhTests.Graft
import QedhTests.CounterKeywords
import QedhTests.TurnActivity
import QedhTests.Sagas
import QedhTests.Modes
import QedhTests.ModalAbilities
import QedhTests.CombatParticipation
import QedhTests.CombatTiming
import QedhTests.ObjectReferences
import QedhTests.PaidObjects
import QedhTests.ZonePayments
import QedhTests.Planeswalkers
import QedhTests.Kindred
import QedhTests.SpellTiming
import QedhTests.Creatures
import QedhTests.Enchantments
import QedhTests.Artifacts
import QedhTests.LoyaltyDefense
import QedhTests.Vanguard
import QedhTests.PowerToughness
import QedhTests.Exchange
import QedhTests.Multiplication
import QedhTests.Printing
import QedhTests.TypeLine
import QedhTests.ManaAbilities
import QedhTests.ManaCost
import QedhTests.CardNames
import QedhTests.Stickers
import QedhTests.Counters
import QedhTests.Damage
import QedhTests.DamageReplacement
import QedhTests.DamageRedirection
import QedhTests.Destruction
import QedhTests.Discard
import QedhTests.StateTriggers
import QedhTests.TapTriggers
import QedhTests.ManaSubstitutions
import QedhTests.SpellAdditions
import QedhTests.GraveyardCasting
import QedhTests.Storm
import QedhTests.SpellTapPayments
import QedhTests.Expend
import QedhTests.ReturnCasting
import QedhTests.HandAbilities
import QedhTests.Draw
import QedhTests.Life
import QedhTests.Costs
import QedhTests.Priority
import QedhTests.TargetRules
import QedhTests.VariableTargets
import QedhTests.Divisions
import QedhTests.ResolutionDivisions
import QedhTests.SpecialActions
import QedhTests.AbilityZones
import QedhTests.Copies
import QedhTests.FirstChapter
import QedhTests.GameResults
import Qedh
import QedhTests.BasicPlay
import QedhTests.Play
import QedhTests.Abilities
import QedhTests.Inspection
import QedhTests.RulebookScenarios
import QedhTests.TargetBindings
import QedhTests.BaseRules

namespace Qedh.Tests
open Cards

private def atPlace (f : Face Text) (place : Place) (owner : Player := .one) : Card Text :=
  { printed := f, owner, place }

private def r (slot : Nat) : Ref := ⟨slot, 0⟩
private def green := Mana.colored .green
private def blue := Mana.colored .blue
private def land := atPlace forest (.battlefield .one)
private def bear := atPlace grizzlyBears (.battlefield .one)
private def magistrate := atPlace drannithMagistrate (.battlefield .two) .two

#guard
  let payment : Payment := {
    spent := [.colored .green], substitutions := [.delve (r 1)], spellOrder := [.zone 0, .mana]}
  let legacy := Lean.Json.mkObj [("taps", .arr #[]), ("spent", Lean.toJson payment.spent)]
  (Lean.fromJson? (Lean.toJson payment)).toOption == some payment &&
    (Lean.fromJson? (α := Payment) legacy).toOption == some {spent := payment.spent}

#guard (do
  let watcher : Face Text := {
    name := "Empty-hand observer", types := [.artifact]
    abilities := [.text (.triggered (.state (.neg (.atLeast (.handSize .controller) (.constant 1)))) {})]}
  let s := ({cards := [atPlace watcher (.battlefield .one)]} : State Text).observeStateTriggers book
  guard (s.waiting.length == 1)
  return (XMage.roundTripState s).toOption == some s) == some true

-- Ordinary actions use priority, the derived stack, personal zones and the turn's land count.
private def hand : State Text where
  cards := [atPlace grizzlyBears .hand, atPlace forest .hand, land, land]

-- The replay interface checks the very move it would take. Checking a cast
-- preserves the hand, mana sources and priority. Taking it leaves it on the stack.
private def castBears := XMage.MoveSpec.cast .one "Grizzly Bears" none
#guard (XMage.replayFrom book hand [
  .expectLegal castBears true, .expectLegal (.exact (.act .two .pass)) false,
  .expectLegal (.exact (.act .one (.cast (r 0) []))) false]).toOption == some hand
#guard (XMage.replayFrom book hand [.play castBears]).toOption.any fun s =>
  s.stack.map StackObject.id == [.spell ⟨0, 1⟩] && s.step == hand.step
#guard !(XMage.replayFrom book hand [.play (.exact (.act .two .pass))]).isOk

example : Legal book hand .one (.cast (r 0) []) := by decide
example : ¬ Legal book { hand with step := .beginCombat } .one (.cast (r 0) []) := by decide
example : ¬ Legal book { hand with cards := hand.cards ++ [atPlace giantGrowth (.stack .two)] }
    .one (.cast (r 0) []) := by decide
example : Legal book hand .one (.playLand (r 1)) := by decide
example : ¬ Legal book { hand with landsPlayed := .both 1 } .one (.playLand (r 1)) := by decide
example : ¬ Legal book hand .one (.cast (r 1) []) := by decide
example : ¬ Legal book hand .two .pass := by decide
example : ¬ Legal book { hand with window := .priority .two } .two (.playLand (r 1)) := by decide
example : ¬ Legal book hand .one (.playLand (r 99)) := by decide

-- No printed cost is unpayable in this fragment. A cost of zero is payable.
private def withCost (c : Option PrintedManaCost) : State Text :=
  { cards := [atPlace { grizzlyBears with cost := c } .hand] }

example : Legal book (withCost (some {})) .one (.cast (r 0) []) := by decide
example : ¬ Legal book (withCost none) .one (.cast (r 0) []) := by decide

-- An instant may respond. Its target must be a current battlefield creature.
private def combat : State Text where
  cards := [atPlace giantGrowth .hand, bear, land, atPlace grizzlyBears (.stack .two)]
  active := .two
  step := .beginCombat

example : Legal book combat .one (.cast (r 0) [.object (r 1)]) := by decide
example : ¬ Legal book combat .one (.cast (r 0) []) := by decide
example : ¬ Legal book combat .one (.cast (r 0) [.player .one]) := by decide
example : ¬ Legal book combat .one (.cast (r 0) [.object (r 2)]) := by decide
example : ¬ Legal book combat .one (.cast (r 0) [.object (r 3)]) := by decide
example : ¬ Legal book combat .one (.cast (r 0) [.object ⟨1, 1⟩]) := by decide

-- The Wurm permission is local to its own object, actor, library and decision point.
private def search : State Text where
  cards := [atPlace panglacialWurm .library, atPlace grizzlyBears .library, land, land]
  mana := .both (List.replicate 5 .colorless)
  window := .searching .one .one
  active := .two
  step := .beginCombat

private def wurm := Action.cast (r 0) []

example : Legal book search .one wurm := by decide
example : ¬ Legal book search .one (.cast (r 1) []) := by decide
example : ¬ Legal book { search with window := .searching .one .two } .one wurm := by decide
example : ¬ Legal book { search with window := .searching .two .one } .one wurm := by decide
example : ¬ Legal book { search with window := .resolving } .one wurm := by decide
example : ¬ Legal book { search with window := .priority .one } .one wurm := by decide
example : ¬ Legal book { search with mana := .both [] } .one wurm := by decide
example : ¬ Legal book { search with
    cards := [atPlace panglacialWurm .library, land]
    mana := .both (List.replicate 6 .colorless) } .one wurm := by decide
example : ¬ Legal book search .one (.tapForMana (r 2) green) := by decide
example : Legal book { search with window := .manaPayment .one } .one (.tapForMana (r 2) green) := by decide

private def restricted : State Text := { search with cards := search.cards ++ [magistrate] }

example : ¬ Legal book restricted .one wurm := by decide
example : Legal book { search with cards := search.cards ++ [magistrate.enter .graveyard] }
    .one wurm := by decide
example : Legal book { hand with cards := hand.cards ++ [magistrate] } .one (.cast (r 0) []) := by decide

-- Layer 2 and layer 6 affect which grants, prohibitions and mana abilities exist.
private def gainControl : Effect Text where
  layer := .control
  timestamp := 0
  selector := .ref (r 4)
  change := .setController .one

private def silence (target : Ref) : Effect Text where
  layer := .ability
  timestamp := 0
  selector := .ref target
  change := .setAbilities []

example : Legal book { restricted with effects := [gainControl] } .one wurm := by decide
example : Legal book { restricted with effects := [silence (r 4)] } .one wurm := by decide
example : ¬ Legal book { search with effects := [silence (r 0)] } .one wurm := by decide
example : ¬ Legal book { search with effects := [silence (r 2)] } .one wurm := by decide

-- A layer-5 characteristic-defining ability precedes an older ordinary effect.
private def colorEffect (c : Color) (stamp : Nat) (cda : Bool) : Effect Text where
  layer := .color
  timestamp := stamp
  characteristicDefining := cda
  change := .setColors [c]

private def coloredHand : State Text :=
  { hand with effects := [colorEffect .red 1 false, colorEffect .blue 9 true] }

example : (coloredHand.board.lookup (r 0)).map (·.values.face.colors) = some [.red] := by decide

-- Each source taps at most once. Creature lands also obey the continuous-control condition.
example : ¬ CanFund { exact := [green, blue] } [] [[green, blue]] := by decide
example : CanFund { exact := [green, blue] } [] [[green, blue], [green]] := by decide
example : ¬ CanFund { exact := [.colorless] } [green] [] := by decide
example : CanFund { generic := 1 } [green] [] := by decide
example : ¬ Legal book { hand with cards := [{ land with tapped := true }] }
    .one (.tapForMana (r 0) green) := by decide

private def animate : Effect Text where
  layer := .typeLine
  timestamp := 0
  change := .setTypes [.land, .creature]

private def setStats (pt : Stats) (time : Nat) : Effect Text where
  layer := .ptSet
  timestamp := time
  change := .setStats pt

private def animated : State Text where
  cards := [land]
  effects := [animate, setStats ⟨1, 1⟩ 0]

example : ¬ Legal book animated .one (.tapForMana (r 0) green) := by decide
example : Legal book { animated with cards := [{ land with controlledSinceTurnBegan := some .one }] }
    .one (.tapForMana (r 0) green) := by decide

example : ¬ Legal book { animated with cards := [{ land with controlledSinceTurnBegan := some .two }] }
    .one (.tapForMana (r 0) green) := by decide

-- Earlier sublayers win scheduling priority even when their timestamps are later.
-- Within 7b the most recent setting takes effect. Growth then adds three to it.
private def damaged : State Text where
  cards := [{ bear with damage := 5 }]
  effects := [growthEffect (r 0) 3, setStats ⟨3, 3⟩ 9, setStats ⟨1, 1⟩ 1]

example : (damaged.board.lookup (r 0)).bind Object.creatureStats = some ⟨6, 6⟩ := by decide
example : Stable damaged := by decide
example : pending { damaged with effects := [] } = [.die (r 0) .lethalDamage] := by decide

private def durable : Card Text :=
  { bear with printed.abilities := [.keyword .indestructible], damage := 5 }

example : Stable { damaged with cards := [durable], effects := [] } := by decide
example : pending { damaged with cards := [durable], effects := [setStats ⟨2, 0⟩ 1] } =
    [.die (r 0) .zeroToughness] := by decide

example : (stateBasedRound { damaged with effects := [], window := .resolving } []).isNone := by decide

-- One doomed creature is keeping another alive. Remove the first in a batch,
-- recalculate the board, then remove the second in a fresh batch.
private def anthem : Effect Text where
  layer := .ptModify
  timestamp := 0
  selector := .both (.both (.ref (r 1)) .hasStats)
    (.existsOnBoard (.both (.ref (r 0)) (.inZone .battlefield)))
  change := .addStats ⟨1, 1⟩

private def cascade : State Text where
  cards := [{ bear with damage := 2 }, { bear with damage := 2 }]
  effects := [anthem]

private def next (s : State Text) (order : List Nat := []) := (stateBasedRound s order).getD s

example : pending cascade = [.die (r 0) .lethalDamage] := by decide
example : ¬ Legal book cascade .one .pass := by decide
example : pending (next cascade) = [.die (r 1) .lethalDamage] := by decide
example : ((next cascade).board.lookup (r 0)).isNone := by decide
example : ((next cascade).board.lookup ⟨0, 1⟩).map Object.zone = some (.graveyard .one) := by decide
set_option maxHeartbeats 2000000 in
private theorem cascade_stable : Stable (next (next cascade)) := by decide +kernel
private theorem stateBased_witness (s : State Text) (success : (stateBasedRound s []).isSome = true) :
    stateBasedRound s [] = some (next s) := by
  unfold next
  cases h : stateBasedRound s [] <;> simp_all

example : Settles cascade (next (next cascade)) :=
  .batch [] (stateBased_witness cascade (by decide +kernel))
    (.batch [] (stateBased_witness (next cascade) (by decide +kernel)) (.stable cascade_stable))

private def simultaneous := { cascade with effects := [] }

example : pending simultaneous = [.die (r 0) .lethalDamage, .die (r 1) .lethalDamage] := by decide
example : ((next simultaneous [1, 0]).board.inZone (.graveyard .one)).map
    (·.ref.slot) = [1, 0] := by decide
example : (next { cascade with life := .both 0 }).outcome = some .draw := by decide
example : (next { cascade with life := ⟨20, 0⟩ }).outcome = some (.winner .one) :=
  by decide
example : Legal book { search with life := .both 0 } .one wurm := by decide
example : ¬ Legal book { search with outcome := some .draw } .one wurm := by decide

end Qedh.Tests
