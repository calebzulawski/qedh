import QedhTests.XMage.Snapshot

namespace Qedh.Tests.BlockDeclarations
open Cards

private def r (i : Nat) : Ref := ⟨i,0⟩
private def permanent (f : Face Text) (p : Player) : Card Text :=
  {printed := f, owner := p, place := .battlefield p, controlledSinceTurnBegan := some p}
private def creature (keys : List Keyword) : Face Text := {grizzlyBears with abilities := keys.map Ability.keyword}
private def passes : List Move := [.act .one .pass, .act .two .pass]
private def block (pairs : List Block) := Move.act .two (.block pairs)

-- In the general declaration relation, both a multi-blocking creature and a
-- multiply blocked creature have one role event but multiple pair events.
theorem declaration_facts :
    let a := r 0
    let b := r 1
    let c := r 2
    let d := r 3
    let pairs : List Block := [⟨c,a⟩,⟨d,a⟩,⟨c,b⟩]
    let facts := blockDeclarationEvents [(a,some (.player .two)),(b,none)] pairs
    facts.count (.blocks c) = 1 ∧ facts.count (.becomesBlocked a) = 1 ∧
    facts.count (.blocksCreature ⟨c,b⟩) = 1 ∧ facts.count (.blockedByCreature ⟨a,c⟩) = 0 ∧
    facts.count (.blockedByCreature ⟨c,a⟩) = 1 ∧ facts.length = 10 := by decide

/-- Two separately printed instances of bushido trigger independently. Two
blockers on the same attacker do not double either instance. The blocker's
bushido is stacked in APNAP order before either player gets priority. -/
theorem bushido_instances : (do
    let s : State Text := {cards := [permanent (creature [.bushido 1, .bushido 2]) .one,
      permanent (creature [.bushido 1]) .two, permanent grizzlyBears .two], step := .attackers, window := .turnAction}
    let attack ← replay book s ([.act .one (.attack [r 0])] ++ passes)
    let declared ← play? book attack (block [⟨r 1,r 0⟩,⟨r 2,r 0⟩])
    guard (declared.waiting.length == 3 && (declared.priorityHolder? book).isNone)
    let mine := declared.waiting.filter (·.controller == .one)
    let theirs := declared.waiting.filter (·.controller == .two)
    let stack := fun (p : Player) (as : List (AbilityInstance Text)) => Move.stackTriggers p (as.map fun a => .plain a.id [])
    guard (mine.length == 2 && theirs.length == 1 && (play? book declared (stack .two theirs)).isNone)
    let done ← replay book declared ([stack .one mine, stack .two theirs] ++ passes ++ passes ++ passes)
    return ((done.board.lookup (r 0)).bind (·.creatureStats), (done.board.lookup (r 1)).bind (·.creatureStats))) =
    some (some ⟨5,5⟩, some ⟨3,3⟩) := by decide +kernel

/-- A returned attacker need never have attacked. Declaring no blockers still
triggers its ability, including a reference to the player actually attacked. -/
theorem unblocked_entrant : (do
    let trigger := Trigger.blocking {kinds := [.attacksUnblocked], creature := .thisObject, defender := some (.player .opponents)}
    let f := {grizzlyBears with abilities := [.text (.triggered trigger
      {instructions := [.adjustLife (.opponentsOf .attackedPlayer) .gain (.constant 1)]})]}
    let s : State Text := {cards := [permanent f .one], enteredAttackers := [r 0], step := .blockers, window := .turnAction}
    guard (s.blockStatus? (r 0) == some .undetermined)
    let declared ← play? book s (block [])
    let [a] := declared.waiting | none
    guard (a.origin == .trigger trigger (.blocking (.attacksUnblocked (r 0) (some (.player .two)))) &&
      declared.blockStatus? (r 0) == some .unblocked && declared.attackers.isEmpty)
    let result ← replay book declared ([.stackTriggers .one [.plain a.id []]] ++ passes)
    return result.life.one) = some 21 := by decide

/-- A pair trigger retains both objects. Removing one blocker does not create
a new unblocked attack event or substitute a new generation for the departed blocker. -/
theorem blocking_partner : (do
    let trigger := Trigger.blocking {
      kinds := [.blockedByCreature], creature := .thisObject,
      opponent := some (.matching (.hasKeyword .flying) .opponents)}
    let f := {grizzlyBears with abilities := [.text (.triggered trigger {instructions := [
      .adjustLife .controller .gain (.powerOf .blockingPartner)]})]}
    let s : State Text := {
      cards := [permanent f .one, permanent (creature [.flying]) .two, permanent grizzlyBears .two],
      attackers := [r 0], step := .blockers, window := .turnAction}
    let declared ← play? book s (block [⟨r 1,r 0⟩,⟨r 2,r 0⟩])
    let [a] := declared.waiting | none
    let stacked ← play? book declared (.stackTriggers .one [.plain a.id []])
    let gone := stacked.moveToTop (r 1) .exile
    let result ← replay book gone passes
    return (result.life.one, result.blockStatus? (r 0), result.waiting.isEmpty)) = some (22,some .blocked,true) := by decide

/-- A legally announced ability can lose its unblocked target to an identical
activation higher on the stack. Only the first resolution changes status. -/
theorem repeated_block_effect : (do
    let runner ← XMage.catalog.find? (·.name == "Trap Runner")
    let alpha ← XMage.catalog.find? (·.name == "Somberwald Alpha")
    let s : State Text := {cards := [permanent grizzlyBears .one, permanent runner .two, permanent runner .two,
      permanent alpha .one], attackers := [r 0], step := .blockers, window := .turnAction}
    let activate := fun i => Move.act .two (.activate (r i) 0 [.object (r 0)])
    let start ← replay book s [block [], .act .one .pass, activate 1, activate 2]
    let marked ← replay book start [.act .two .pass, .act .one .pass]
    let [a] := marked.waiting | none
    guard (marked.currentBlocks.isEmpty && marked.blockStatus? (r 0) == some .blocked &&
      a.origin.subject? == some (r 0))
    let done ← replay book marked ([.stackTriggers .one [.plain a.id []]] ++ passes ++ passes)
    return (done.stack.isEmpty && done.waiting.isEmpty, done.blockedByEffects,
      (done.board.lookup (r 0)).bind (·.creatureStats))) = some (true,[r 0],some ⟨3,3⟩) := by decide +kernel

/-- An attacker can enter unblocked at end of combat even if blockers were
skipped. The defender cannot activate Trap Runner after that skipped step. -/
theorem skipped_blockers_window : (do
    let runner ← XMage.catalog.find? (·.name == "Trap Runner")
    let body : AbilityBody := {instructions := [.putAttacking (.specific (r 1)) .controller (.player (.specified .two))]}
    let spell : Face Text := {name := "Late entry", types := [.instant], cost := some {}, abilities := [.text (.spell body)]}
    let s : State Text := {cards := [permanent runner .two, {printed := grizzlyBears, owner := .one, place := .graveyard},
      {printed := spell, owner := .one, place := .hand}], step := .attackers, window := .turnAction}
    let endStep ← replay book s ([.act .one (.attack [])] ++ passes)
    let after ← replay book endStep ([.act .one (.cast (r 2) [])] ++ passes ++ [.act .one .pass])
    let entrant := (r 1).next
    return (after.step, after.blockStatus? entrant, after.afterBlockers,
      isLegal book after .two (.activate (r 0) 0 [.object entrant]))) = some (.endCombat,some .unblocked,false,false) := by decide

private def blockPosition (attacker : Face Text) (keys : List Keyword := []) (lands : List (Card Text) := []) : State Text :=
  {cards := [permanent attacker .one, permanent (creature keys) .two, permanent grizzlyBears .two,
    permanent grizzlyBears .one] ++ lands, attackers := [r 0, r 3], step := .blockers, window := .turnAction}

theorem after_blockers_cast : (do
    let limitation := AbilityText.staticRules {prohibitions := [.cast (.both .sameObject (.neg (.atTiming .afterBlockers)))]}
    let spell : Face Text := {
      name := "Restricted instant", types := [.instant], cost := some {},
      abilities := [.text (.spell {}), .text (.scoped (.only [.hand]) limitation)]}
    let s : State Text := {
      cards := [{printed := spell, owner := .one, place := .hand}, permanent grizzlyBears .one],
      step := .attackers, window := .turnAction}
    let cast := Move.act .one (.cast (r 0) [])
    let skipped ← replay book s ([.act .one (.attack [])] ++ passes)
    let declared ← play? book s (.act .one (.attack [r 1]))
    let after ← replay book declared (passes ++ [block []])
    return ((play? book skipped cast).isNone && (play? book declared cast).isNone && (play? book after cast).isSome)) =
    some true := by decide

#guard (do
  let s := blockPosition (creature [.bushido 1])
  let marked ← play? book s (block [⟨r 1,r 0⟩])
  let saved := marked.becomeBlocked book (r 3)
  let loaded ← (XMage.roundTripState saved).toOption
  let [a] := loaded.waiting | none
  let stack := Move.stackTriggers .one [.plain a.id []]
  return saved == loaded && loaded.blockStatus? (r 3) == some .blocked &&
    (play? book saved stack).isSome && play? book loaded stack == play? book saved stack) == some true

theorem menace_and_shadow :
    let single := fun (s : State Text) => isLegal book s .two (.block [⟨r 1,r 0⟩])
    let menace := blockPosition (creature [.menace,.menace])
    isLegal book menace .two (.block []) ∧ !single menace ∧
    !isLegal book menace .two (.block [⟨r 1,r 0⟩,⟨r 2,r 3⟩]) ∧
    isLegal book menace .two (.block [⟨r 1,r 0⟩,⟨r 2,r 0⟩]) ∧
    !single (blockPosition (creature [.shadow])) ∧ !single (blockPosition grizzlyBears [.shadow]) ∧
    single (blockPosition (creature [.shadow,.shadow]) [.shadow]) := by decide

/-- CR 702.14d, alongside positive, negative and compound land qualifications. -/
theorem landwalk :
    let walk := fun quality => Keyword.landwalk quality
    let can := fun quality land =>
      let s := blockPosition (creature [walk quality,walk quality]) [walk quality] [permanent land .two]
      isLegal book s .two (.block [⟨r 1,r 0⟩])
    let snow := {forest with supertypes := [.snow]}
    let snowForest := FaceCriterion.both (.hasSupertype .snow) (.hasSubtype .forest)
    !can (.hasSubtype .forest) forest ∧ can (.neg (.hasSupertype .basic)) forest ∧
    !can (.neg (.hasSupertype .basic)) snow ∧ can snowForest forest ∧ !can snowForest snow := by decide

end Qedh.Tests.BlockDeclarations
