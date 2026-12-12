import Qedh.Play
import Qedh.Cards
import Qedh.Rules.CR701Support
import Qedh.Rules.CR702Modular

namespace Qedh.Tests.CounterKeywords
open Cards

set_option maxRecDepth 6000

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot,generation⟩
private def card (face : Face Text) (place : Place) (owner := Player.one) : Card Text :=
  {printed := face,place,owner}
private def artifactCreature : Face Text :=
  {name := "Artifact creature", types := [.artifact,.creature], stats := some ⟨1,1⟩}
private def passes : List Move := [.act .one .pass,.act .two .pass]
private def resolve (s : State Text) := replay book s passes

/-- CR 702.43. Both abilities see the inventory before the lethal batch.
They independently target and create counters. The controller may decline one. -/
theorem modular_uses_last_counters : (do
    let face := {artifactCreature with stats := some ⟨0,0⟩, abilities := Ability.modular 1 ++ Ability.modular 2}
    let start : State Text := {cards := [card face (.stack .one),
      card artifactCreature (.battlefield .two) .two,card grizzlyBears (.battlefield .one)]}
    let entered ← resolve start
    guard (entered.countersAt? (.object (r 0 1)) == some [.plusOne,.plusOne,.plusOne])
    let marked := changeCounterBatch book entered.board entered [⟨.object (r 0 1),.minusOne,3,some .two,true⟩]
    let dead ← stateBasedRound marked [] (book := book)
    let [a,b] := dead.waiting | none
    let choice := fun dst => Move.stackTriggers .one
      [.plain a.id [.object dst],.plain b.id [.object dst]]
    guard ((play? book dead (choice (r 2))).isNone && (play? book dead (choice (r 0 2))).isNone)
    let stacked ← play? book dead (choice (r 1))
    let declined ← replay book stacked (passes ++ [.confirm .one false])
    let accepted ← replay book stacked (passes ++ [.confirm .one true])
    let done ← replay book declined (passes ++ [.confirm .one true])
    let both ← replay book accepted (passes ++ [.confirm .one true])
    return done.countersAt? (.object (r 1)) == some (List.replicate 3 .plusOne) &&
      both.countersAt? (.object (r 1)) == some (List.replicate 6 .plusOne)) = some true := by decide +kernel

private def colorsPaid := [Mana.colored .red,.colored .red,.colored .green,.colorless]

/-- CR 702.44a,b,d. Two occurrences contribute separately. A type change
cannot change the counter kind, and only distinct colors of spent mana count. -/
theorem sunburst_ignores_type_changes : (do
    let relic : Face Text := {
      name := "Relic", types := [.artifact], cost := some {generic := 4},
      abilities := [Ability.sunburst,Ability.sunburst]}
    let animation : Effect Text := {
      layer := .typeLine, selector := .hasType .artifact,
      change := .typeLine [.addTypes [.creature]], timestamp := 1}
    let stats : Effect Text := {
      layer := .ptSet, selector := .hasType .artifact,
      change := .setStats ⟨1,1⟩, timestamp := 2}
    let start : State Text := {
      cards := [card relic .hand], mana := ⟨colorsPaid,[]⟩,
      effects := [animation,stats]}
    let cast ← play? book start (.act .one (.cast (r 0) []) {spent := colorsPaid})
    let entered ← resolve cast
    let creature ← entered.board.lookup (r 0 2)
    let uncast := enterBattlefield book start (r 0) .one
    let replacement := enterBattlefield book cast (r 0 1) .one
    return creature.values.face.types.contains .creature &&
      creature.card.counters == List.replicate 4 (.named "charge") &&
      uncast.countersAt? (.object (r 0 1)) == some [] &&
      replacement.countersAt? (.object (r 0 2)) == some []) = some true := by decide +kernel

/-- CR 702.44a–c. Mana from an alternative and two additional payments counts.
The creature and the modular variant use the same distinct-color calculation. -/
theorem sunburst_uses_actual_cast_price : (do
    let costRule := fun change => Ability.text (.staticRules {costRules := [{onlySelf := true,change}]})
    let pricing := [costRule (.alternative {mana.exact := [.colored .red]}),
      costRule (.additional {mana.exact := [.colored .green]} false),
      costRule (.additional {mana.exact := [.colored .red],mana.generic := 1} false)]
    let castForm := fun abilities => {artifactCreature with cost := some {generic := 9}, abilities := pricing ++ abilities}
    let entered := fun abilities => do
      let start : State Text := {cards := [card (castForm abilities) .hand], mana := ⟨colorsPaid,[]⟩}
      let cast ← play? book start (.act .one (.cast (r 0) [] .ordinary {alternative := some 0}) {spent := colorsPaid})
      let done ← resolve cast
      done.countersAt? (.object (r 0 2))
    return entered [Ability.sunburst] == some [.plusOne,.plusOne] &&
      entered (Ability.modular .colorsSpentToCast) == some [.plusOne,.plusOne]) = some true := by decide +kernel

/-- CR 701.41a. A permanent excludes itself. Surviving targets include
opponents' creatures and resolve together. Zero is a legal target count. -/
theorem support_targets : (do
    let permanent := {grizzlyBears with abilities := [.text (.triggered .selfEnters (AbilityBody.support .permanent 2))]}
    let instant : Face Text := {
      name := "Support spell", types := [.instant], cost := some {},
      abilities := [.text (.spell (AbilityBody.support .instantOrSorcery 2))]}
    let state : State Text := {cards := [card permanent (.battlefield .one),
      card grizzlyBears (.battlefield .one),card grizzlyBears (.battlefield .two) .two,
      card instant .hand,card grizzlyBears .graveyard]}
    let queued := recordEvent book state (.enteredBattlefield (r 0))
    let [trigger] := queued.waiting | none
    let choose := fun targets => play? book queued (.stackTriggers .one [.plain trigger.id (targets.map Target.object)])
    guard ((choose [r 0]).isNone && (choose [r 1,r 1]).isNone && (choose [r 4]).isNone && (choose []).isSome)
    let stacked ← choose [r 1,r 2]
    let both ← resolve stacked
    let remaining ← resolve (exileTogether book stacked [r 1])
    let cast ← play? book state (.act .one (.cast (r 3) [.object (r 0),.object (r 2)]))
    let spell ← resolve cast
    return [both.countersAt? (.object (r 0)),both.countersAt? (.object (r 1)),
      both.countersAt? (.object (r 2)),remaining.countersAt? (.object (r 2)),
      spell.countersAt? (.object (r 0))] == [some [],some [.plusOne],some [.plusOne],some [.plusOne],some [.plusOne]]) =
    some true := by decide +kernel

private def evolvesWith (abilities : List (Ability Text)) : State Text :=
  {cards := [card {artifactCreature with abilities} (.battlefield .one),
    card {grizzlyBears with stats := some ⟨0,2⟩} (.battlefield .one),
    card grizzlyBears (.battlefield .two) .two]}

/-- CR 702.100a,c–d. Toughness alone triggers each occurrence. The first
placement can invalidate the second condition. A noncreature supplies neither stat. -/
theorem evolve_rechecks_creature_stats : (do
    let state := evolvesWith [Ability.evolve,Ability.evolve]
    let opposing := recordEvent book state (.enteredBattlefield (r 2))
    let queued := recordEvent book state (.enteredBattlefield (r 1))
    let [a,b] := queued.waiting | none
    let stacked ← play? book queued (.stackTriggers .one [.plain a.id,.plain b.id])
    let done ← replay book stacked (passes ++ passes)
    let noncreature : Effect Text := {
      layer := .typeLine,selector := .ref (r 1),timestamp := 1,
      change := .typeLine [.removeTypes [.creature],.addTypes [.artifact]]}
    let changed ← replay book {stacked with effects := [noncreature]} (passes ++ passes)
    return opposing.waiting.isEmpty && done.countersAt? (.object (r 0)) == some [.plusOne] &&
      changed.countersAt? (.object (r 0)) == some []) = some true := by decide +kernel

/-- CR 608.2h and 702.100b. Compare the departed creature's last stats.
Only a successful placement can then trigger an ability that sees evolution. -/
theorem evolve_reads_departure_and_records_placement : (do
    let observer := Ability.text (.triggered (.evolves) {})
    let state := evolvesWith [Ability.evolve,observer]
    let queued := recordEvent book state (.enteredBattlefield (r 1))
    let [trigger] := queued.waiting | none
    let stacked ← play? book queued (.stackTriggers .one [.plain trigger.id])
    let gone := exileTogether book stacked [r 1]
    let done ← resolve gone
    let blocked := gone.edit (r 0) fun c => {c with printed.abilities := c.printed.abilities ++
      [.text (.staticRules {counterRules := [⟨.thisObject,none,false,.forbidPlacement⟩]})]}
    let prevented ← resolve blocked
    return done.waiting.map AbilityInstance.origin == [.trigger (.evolves) (.evolved (r 0))] &&
      done.countersAt? (.object (r 0)) == some [.plusOne] && prevented.waiting.isEmpty &&
      prevented.countersAt? (.object (r 0)) == some []) = some true := by decide +kernel

end Qedh.Tests.CounterKeywords
