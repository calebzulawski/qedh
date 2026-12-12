import Qedh.Play
import Qedh.Cards
import Qedh.Rules.CR701Adapt
import Qedh.Rules.CR701Investigate
import Qedh.Rules.CR701Populate
import Qedh.Rules.CR702CombatBonuses
import Qedh.Rules.CR702CombatDamageTriggers
import Qedh.Rules.CR702CounterActivations
import Qedh.Rules.CR702Soulshift
import Qedh.Rules.CR702Ravenous

namespace Qedh.Tests.KeywordActions
open Cards

set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

private def r (slot : Nat) : Ref := ⟨slot, 0⟩
private def passes : List Move := [.act .one .pass, .act .two .pass]
private def afterTokenCost : List Move := .stateBased [] :: passes

private def card (face : Face Text) (owner : Player) (place : Place) (position := 0) : Card Text :=
  {printed := face, owner, place, position}

private def spell (instruction : Instruction []) : Card Text :=
  card {
    name := "Keyword action"
    types := [.instant]
    abilities := [.text (.spell {instructions := [instruction]})]
  } .one (.stack .one)

private def bear (p := Player.one) : Card Text := card grizzlyBears p (.battlefield p)
private def tokens (s : State Text) := (s.board.inZone .battlefield).filter (·.card.isToken)

/-- CR 701.36a–b. The menu uses controller and creature token status. The
new token inherits copiable values and goes through token replacements. -/
theorem populate_uses_copiable_values : (do
    let controlled := {bear .two with
      place := .battlefield .one
      kind := .token
      counters := [.plusOne]
      tapped := true}
    let opponent := {(bear .two) with kind := .token}
    let artifact := {card (PredefinedToken.food.face) .one (.battlefield .one) with kind := .token}
    let doubler : Face Text := {
      name := "Doubler"
      types := [.enchantment]
      abilities := [.text (.staticRules {tokenReplacements := [{change := .copies 2}]})]}
    let s : State Text := {cards := [spell .populate, controlled, opponent, artifact, bear,
      card doubler .one (.battlefield .one)]}
    let choosing ← replay book s passes
    guard (choosing.resolutionOffer? book == some ⟨some .one, .selectObject [r 1]⟩ &&
      (play? book choosing (.selectObject .one (r 2))).isNone)
    let done ← play? book choosing (.selectObject .one (r 1))
    let copies := (tokens done).filter (fun o => o.ref.slot ≥ 6)
    let empty ← replay book {cards := [spell .populate, opponent, artifact, bear]} passes
    return copies.length == 2 && copies.all (fun o => o.controllerOrOwner == .one &&
      o.values.face.name == grizzlyBears.name && o.powerToughness == some ⟨2,2⟩ && !o.card.tapped) &&
      empty.resolutionPrompt.isNone && (tokens empty).length == 2) = some true := by decide +kernel

/-- CR 701.39a. Derive the toughness before opening the choice. Only the
tied controlled minima are offered, and a smaller opposing creature is ignored. -/
theorem bolster_uses_current_toughness : (do
    let larger := {(bear) with printed := {grizzlyBears with stats := some ⟨1,3⟩}}
    let smaller := {(bear .two) with printed := {grizzlyBears with stats := some ⟨1,1⟩}}
    let effect := modifyUntilEndOfTurn (r 1) ⟨0,-1⟩ 1
    let s : State Text := {
      cards := [spell (.bolster 2), larger, bear, larger, smaller]
      effects := [effect]}
    let choosing ← replay book s passes
    guard (choosing.resolutionOffer? book == some ⟨some .one,.selectObject [r 1,r 2]⟩ &&
      (play? book choosing (.selectObject .one (r 3))).isNone)
    let done ← play? book choosing (.selectObject .one (r 1))
    return (← done.cards[1]?).counters == [.plusOne,.plusOne] && (← done.cards[2]?).counters.isEmpty) =
    some true := by decide +kernel

/-- CR 701.46a. Two activations check the permanent separately on resolution.
A shield counter does not interfere with the first placement. -/
theorem adapt_checks_current_counters : (do
    let action := Ability.text (.activated {} {instructions := [Instruction.adapt (.constant 2)]})
    let creature := {bear with printed := {grizzlyBears with abilities := [action]}, counters := [.shield]}
    let s : State Text := {cards := [creature]}
    let activate := Move.act .one (.activate (r 0) 0 [])
    let both ← replay book s [activate, activate]
    let first ← replay book both passes
    let second ← replay book first passes
    return (← first.cards[0]?).counters == [.plusOne,.plusOne,.shield] && second.cards == first.cards &&
      second.stack.isEmpty) = some true := by decide +kernel

/-- CR 111.10f, 701.16a. Investigate creates an artifact with its own ability.
The token pays its cost and leaves before the controller draws. -/
theorem investigate_then_redeem_clue : (do
    let s : State Text := {
      cards := [spell .investigate, card forest .one .library]
      mana := ⟨[.colorless, .colorless], []⟩}
    let created ← replay book s passes
    let [clue] := tokens created | none
    guard (clue.values.face.name == "Clue Token" && clue.values.face.colors.isEmpty &&
      clue.values.face.types == [.artifact] && clue.values.face.subtypes == [.classified .artifact "Clue"])
    let paid ← play? book created (.act .one (.activate clue.ref 0 []) {spent := [.colorless,.colorless]})
    guard ((tokens paid).isEmpty && paid.library .one == [r 1] && (paid.mana .one).isEmpty)
    let done ← replay book paid afterTokenCost
    return (← done.cards[1]?).place == .hand) = some true := by decide +kernel

/-- CR 111.10b. Food's activation pays and sacrifices before it gains life. -/
theorem redeem_food : (do
    let food := {card (PredefinedToken.food.face) .one (.battlefield .one) with kind := .token}
    let s : State Text := {cards := [food], mana := ⟨[.colorless,.colorless],[]⟩}
    let paid ← play? book s (.act .one (.activate (r 0) 0 []) {spent := [.colorless,.colorless]})
    guard ((tokens paid).isEmpty && paid.life.one == 20 && (paid.mana .one).isEmpty)
    let done ← replay book paid afterTokenCost
    return done.life.one) = some 23 := by decide +kernel

/-- CR 111.10e. The scry decision precedes the draw. -/
theorem redeem_shard : (do
    let shard := {card (PredefinedToken.shard.face) .one (.battlefield .one) with kind := .token}
    let s : State Text := {
      cards := [shard, card forest .one .library, card forest .one .library 1]
      mana := ⟨[.colorless,.colorless],[]⟩}
    let paid ← play? book s (.act .one (.activate (r 0) 0 []) {spent := [.colorless,.colorless]})
    let choosing ← replay book paid afterTokenCost
    guard (choosing.library .one == [r 1,r 2] && choosing.scryView? .one == some [r 1])
    let done ← play? book choosing (.chooseScry .one ⟨[],[r 1]⟩)
    return (← done.cards[2]?).place == .hand && done.library .one == [(r 1).next]) =
    some true := by decide +kernel

/-- CR 111.10g. Discard is a payment made along with Blood's sacrifice. -/
theorem redeem_blood : (do
    let blood := {card (PredefinedToken.blood.face) .one (.battlefield .one) with kind := .token}
    let s : State Text := {
      cards := [blood, card forest .one .hand, card forest .one .library]
      mana := ⟨[.colorless],[]⟩}
    let payment : Payment := {spent := [.colorless]}
    guard ((play? book s (.act .one (.activate (r 0) 0 []) payment)).isNone)
    let paid ← play? book s (.act .one (.activate (r 0) 0 [] {zonePayments := [(0,r 1),(1,r 0)]}) payment)
    guard ((← paid.cards[1]?).place == .graveyard && (tokens paid).isEmpty && paid.library .one == [r 2])
    let done ← replay book paid afterTokenCost
    return (← done.cards[2]?).place) = some .hand := by decide +kernel

/-- CR 111.10v. Mutagen uses sorcery timing and can target an opposing creature. -/
theorem redeem_mutagen : (do
    let mutagen := {card (PredefinedToken.mutagen.face) .one (.battlefield .one) with kind := .token}
    let s : State Text := {cards := [mutagen, bear .two], mana := ⟨[.colorless],[]⟩}
    let activate := Move.act .one (.activate (r 0) 0 [.object (r 1)]) {spent := [.colorless]}
    guard ((play? book {s with cards := s.cards ++ [spell .nothing]} activate).isNone)
    let paid ← play? book s activate
    let done ← replay book paid afterTokenCost
    return (tokens paid).isEmpty && (← done.cards[1]?).counters == [.plusOne]) =
    some true := by decide +kernel

private def hit (s : State Text) (target : Target) (combat : Bool) : DamageEvent Text :=
  ⟨r 0,s.board.lookup (r 0),target,1,combat⟩

private def stackWaiting (s : State Text) :=
  play? book s (.stackTriggers .one (s.waiting.map fun ability => .plain ability.id))

/-- CR 702.115a–b. Each ingest occurrence reads the actual damaged player.
The first resolution changes the card that is on top for the second. -/
theorem ingest_keeps_damage_recipient : (do
    let s : State Text := {cards := [{bear with printed := {grizzlyBears with abilities := [.ingest,.ingest]}},
      card forest .two .library, card forest .two .library 1, card forest .one .library]}
    let waiting := dealDamage book s [hit s (.player .two) true, hit s (.player .one) false]
    guard (waiting.waiting.length == 2)
    let stacked ← stackWaiting waiting
    let done ← replay book stacked (passes ++ passes)
    return (← done.cards[1]?).place == .exile && (← done.cards[2]?).place == .exile &&
      done.library .one == [r 3]) = some true := by decide +kernel

/-- CR 702.70a–b. Both printed occurrences trigger on player combat damage.
Poison waits for the triggered abilities to resolve. -/
theorem poisonous_triggers_separately : (do
    let s : State Text := {cards := [{bear with printed := {grizzlyBears with abilities :=
      [.poisonous 1,.poisonous 2]}}, bear .two]}
    let waiting := dealDamage book s [hit s (.player .two) true, hit s (.object (r 1)) true]
    guard (waiting.waiting.length == 2 && (waiting.playerCounters .two).isEmpty)
    let stacked ← stackWaiting waiting
    let done ← replay book stacked (passes ++ passes)
    return (done.playerCounters .two).count .poison) = some 3 := by decide +kernel

/-- CR 702.83a–b. Only the lone declared attacker gets the bonus, even
when the side already has another creature attacking. -/
theorem exalted_tracks_declaration : (do
    let observer := {bear with printed := {grizzlyBears with abilities := [.keyword .exalted]}}
    let attacker := {bear with controlledSinceTurnBegan := some .one}
    let s : State Text := {cards := [observer, attacker, attacker], step := .attackers, window := .turnAction}
    let attack := fun refs => Move.act .one (.attack refs)
    let two ← play? book s (attack [r 1,r 2])
    guard (two.waiting.isEmpty)
    let one ← play? book {s with enteredAttackers := [r 2]} (attack [r 1])
    guard (one.waiting.length == 1)
    let stacked ← stackWaiting one
    let done ← replay book stacked passes
    return (done.board.lookup (r 1) |>.bind Object.creatureStats,
      done.board.lookup (r 2) |>.bind Object.creatureStats)) = some (some ⟨3,3⟩,some ⟨2,2⟩) :=
  by decide +kernel

/-- CR 702.68a–b. The blockers declaration observes an entrant attacking.
Each frenzy occurrence buffs its own source when that trigger resolves. -/
theorem frenzy_triggers_for_unblocked_entrant : (do
    let frenzied := {bear with printed := {grizzlyBears with abilities := [.frenzy 1,.frenzy 2]}}
    let s : State Text := {
      cards := [frenzied, bear .two]
      enteredAttackers := [r 0]
      step := .blockers
      window := .turnAction}
    let blocked ← play? book s (.act .two (.block [⟨r 1,r 0⟩]))
    guard blocked.waiting.isEmpty
    let unblocked ← play? book s (.act .two (.block []))
    guard (unblocked.waiting.length == 2)
    let stacked ← stackWaiting unblocked
    let done ← replay book stacked (passes ++ passes)
    return done.board.lookup (r 0) |>.bind Object.creatureStats) = some (some ⟨5,2⟩) := by decide +kernel

/-- CR 702.87a, 702.107a. Both activations use sorcery timing. Level up
leaves the source untapped, while outlast taps it when paying the cost. -/
theorem level_up_and_outlast : (do
    let creature := {bear with
      controlledSinceTurnBegan := some .one
      printed := {grizzlyBears with abilities := [.levelUp {mana.generic := 1}, .outlast {mana.generic := 1}]}}
    let s : State Text := {cards := [creature], mana := ⟨[.colorless,.colorless],[]⟩}
    let activate := fun i => Move.act .one (.activate (r 0) i []) {spent := [.colorless]}
    guard ((play? book {s with step := .endStep} (activate 0)).isNone &&
      (play? book {s with step := .endStep} (activate 1)).isNone)
    let level ← play? book s (activate 0)
    guard (!(← level.cards[0]?).tapped && (← level.cards[0]?).counters.isEmpty)
    let leveled ← replay book level passes
    let outlast ← play? book leveled (activate 1)
    guard ((← outlast.cards[0]?).tapped && (← outlast.cards[0]?).counters == [.named "level"])
    let done ← replay book outlast passes
    return (← done.cards[0]?).counters) = some [.plusOne,.named "level"] := by decide +kernel

/-- CR 702.46a–b. Identical soulshift occurrences can name the same
legal target. Declining one leaves the other free to return it. -/
theorem soulshift_targets_and_choices : (do
    let spirit := {grizzlyBears with subtypes := [.classified .creature "Spirit"]}
    let source := {bear with printed := {spirit with abilities := [.soulshift 2,.soulshift 2]}}
    let s : State Text := {cards := [source, card spirit .one .graveyard, card spirit .two .graveyard,
      card grizzlyBears .one .graveyard]}
    let fired := destroyPermanent book s (r 0)
    guard (fired.waiting.length == 2)
    let stack := fun target => Move.stackTriggers .one (fired.waiting.map fun a => .plain a.id [.object target])
    guard ((play? book fired (stack (r 2))).isNone && (play? book fired (stack (r 3))).isNone)
    let first ← replay book fired (stack (r 1) :: passes)
    let second ← replay book first (.confirm .one false :: passes)
    let choose ← play? book second (.confirm .one true)
    let done ← play? book choose (.selectObject .one (r 1))
    return (← done.cards[1]?).place) = some .hand := by decide +kernel

/-- CR 702.156a. The entry placement uses the announced X. The qualifying
trigger retains X through the permanent's subsequent departure. -/
theorem ravenous_uses_spell_x : (do
    let face := {grizzlyBears with abilities := Ability.ravenous}
    let start := fun x => ({cards := [{card face .one (.stack .one) with announcedX := x},
      card forest .one .library]} : State Text)
    let small ← replay book (start 4) passes
    guard (small.waiting.isEmpty && (← small.cards[0]?).counters.length == 4)
    let large ← replay book (start 5) passes
    guard ((← large.cards[0]?).counters.length == 5 && large.waiting.length == 1)
    let stacked ← stackWaiting large
    let left := destroyPermanent book stacked (r 0).next
    let done ← replay book left passes
    return (← done.cards[1]?).place) = some .hand := by decide +kernel

end Qedh.Tests.KeywordActions
