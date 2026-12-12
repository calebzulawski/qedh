import QedhTests.XMage.Snapshot

namespace Qedh.Tests.AssignedBlocks
open Cards

private def r (n : Nat) : Ref := ⟨n,0⟩
private def field (f : Face Text) (p : Player) : Card Text :=
  {printed := f, owner := p, place := .battlefield p, controlledSinceTurnBegan := some p}
private def passes (p : Player) : List Move := [.act p .pass,.act p.opponent .pass]
private def evasive : Face Text := {grizzlyBears with abilities := [.keyword .flying,.keyword .hexproof,.keyword .menace]}
private def pos : State Text :=
  {cards := [field grizzlyBears .one,field evasive .one,field grizzlyBears .two,field balduvianWarlord .one,
    field grizzlyBears .two], step := .attackers, window := .turnAction}
private def declare (pairs : List Block) := replay book pos
  ([.act .one (.attack [r 0,r 1])] ++ passes .one ++ [.act .two (.block pairs)])
private def activate := Move.act .one (.activate (r 3) 0 [.object (r 2)])
private def pending := do
  let s ← declare [⟨r 2,r 0⟩]
  replay book s ([activate] ++ passes .one)

/-- Balduvian Warlord uses one target. The subsequent choice can name a
hexproof attacker with evasion. It can also name the original attacker. -/
theorem warlord : (do
    let s ← pending
    guard (Play.decision s book == .selectObject .one [r 0,r 1] && s.blockingCreatures.isEmpty &&
      s.blockStatus? (r 0) == some .unblocked && s.blocks == [⟨r 2,r 0⟩] &&
      (play? book s (.selectObject .two (r 1))).isNone && (play? book s (.selectObject .one (r 4))).isNone)
    let same ← play? book s (.selectObject .one (r 0))
    let changed ← play? book s (.selectObject .one (r 1))
    guard (same.currentBlocks == [⟨r 2,r 0⟩] && same.wasBlocked (r 0) &&
      changed.currentBlocks == [⟨r 2,r 1⟩] && changed.blockingCreatures == [r 2] &&
      changed.blocksAlone (r 2) && !changed.wasBlocked (r 0) && changed.wasBlocked (r 1) &&
      !canBlock changed changed.board ⟨r 2,r 1⟩ && changed.stack.isEmpty)
    let damage ← replay book changed (passes .one)
    let hits ← forcedDamage? damage
    let dealt ← play? book damage (.act .one (.damage hits))
    return (hits, dealt.life.two, dealt.cards[1]?.map Card.damage, dealt.cards[2]?.map Card.damage)) =
    some ([⟨r 0,.player .two,2⟩,⟨r 1,.object (r 2),2⟩],18,some 2,some 2) := by decide +kernel

/-- An earlier second blocker counts after it leaves combat. The attacker is
still blocked even after the last remaining blocker is reassigned. -/
theorem other_blocker_history : (do
    let s ← declare [⟨r 2,r 0⟩,⟨r 4,r 0⟩]
    let gone := {s with toCombatState := s.remove [r 4]}
    let choosing ← replay book gone ([activate] ++ passes .one)
    guard (choosing.wasBlocked (r 0) && choosing.blockingCreatures.isEmpty)
    let next ← play? book choosing (.selectObject .one (r 1))
    let damage ← replay book next (passes .one)
    return (damage.currentBlocks, forcedDamage? damage)) =
    some ([⟨r 2,r 1⟩],some [⟨r 1,.object (r 2),2⟩]) := by decide +kernel

private def witness : Face Text :=
  {name := "Observer", types := [.enchantment], abilities := [.text (.triggered
    (.blocking {kinds := [.blocks,.blocksCreature,.becomesBlocked,.blockedByCreature,.attacksUnblocked]}) {})]}
private def events (s : State Text) := s.waiting.filterMap fun a => match a.origin with
  | .trigger _ (.blocking event) _ => some event | _ => none
private def live : State Text :=
  {pos with
    step := .blockers, window := .priority .one, attackers := [r 0,r 1]
    cards := pos.cards ++ [field witness .one]}

/-- Every new pair in a simultaneous effect is found once. Repeating one
pair changes nothing. A creature that already blocks can acquire another
opponent without another blocks occurrence or a new declaration. -/
theorem distinct_occurrences :
    let a := Block.mk (r 2) (r 0)
    let b := Block.mk (r 2) (r 1)
    let c := Block.mk (r 4) (r 0)
    let first := live.assignBlocks book [a,a,c]
    let next := ({first with waiting := []} : State Text).assignBlocks book [a,b,b]
    events first = [.blocks (r 2),.blocks (r 4),.blocksCreature a,.blocksCreature c,
      .becomesBlocked (r 0),.blockedByCreature a,.blockedByCreature c] ∧
    events next = [.blocksCreature b,.becomesBlocked (r 1),.blockedByCreature b] ∧
    next.declaredBlockers = [] ∧ next.assignBlocks book [a,b,c] = next := by decide +kernel

/-- Losing an attacker leaves the creature blocking; losing the blocker ends
its role. A later assignment starts only its new pair, even if it previously
left combat in several different relationships. -/
theorem independent_removal :
    let a := Block.mk (r 2) (r 0)
    let b := Block.mk (r 2) (r 1)
    let st := live.assignBlocks book [a,b]
    let one := st.remove [r 0]
    let noneLeft := one.remove [r 1]
    let clear := st.remove [r 2]
    let resume := ({st with toCombatState := clear, waiting := []} : State Text).assignBlocks book [b]
    one.blockingCreatures = [r 2] ∧ one.currentBlocks = [b] ∧
    noneLeft.isBlockingAlone (r 2) = true ∧ noneLeft.currentBlocks = [] ∧ clear.blockingCreatures = [] ∧
    resume.currentBlocks = [b] ∧ resume.blockPairs = [a,b] ∧
    events resume = [.blocks (r 2),.blocksCreature b,.blockedByCreature b] := by decide +kernel

/-- CR 509.3f. A blocker that gains flying after the first assignment only
qualifies for the second one. Losing flying leaves that trigger waiting. -/
theorem flying_when_assigned :
    let trigger := Trigger.blocking {
      kinds := [.blockedByCreature]
      opponent := some (.matching (.hasKeyword .flying) .opponents)}
    let observer := {witness with abilities := [.text (.triggered trigger {})]}
    let s := {live with cards := live.cards.set 5 (field observer .one)}
    let first := s.assignBlocks book [⟨r 2,r 0⟩]
    let airborne := {first with cards := first.cards.set 2 (field evasive .two)}
    let second := airborne.assignBlocks book [⟨r 2,r 1⟩]
    let grounded := {second with cards := second.cards.set 2 (field grizzlyBears .two)}
    events first = [] ∧ events (airborne.assignBlocks book [⟨r 2,r 0⟩]) = [] ∧
    events grounded = [.blockedByCreature ⟨r 2,r 1⟩] := by decide

/-- Bushido uses the ordinary role triggers on both sides of an assignment.
Removing and reassigning the blocker retriggers its own bushido. -/
theorem bushido_on_assignment :
    let samurai := {grizzlyBears with abilities := [.keyword (.bushido 2)]}
    let s := {live with cards := [field samurai .one,field grizzlyBears .one,field samurai .two]}
    let pair := Block.mk (r 2) (r 0)
    let first := s.assignBlocks book [pair]
    let removed := {first with toCombatState := first.remove [r 2], waiting := []}
    events first = [.blocks (r 2),.becomesBlocked (r 0)] ∧
    events (removed.assignBlocks book [pair]) = [.blocks (r 2)] := by decide

/-- Battle creatures, noncreatures, stale incarnations and attackers that
have left combat are ineligible. Check the actual zone, type and controller. -/
theorem eligibility :
    let hybrid := {grizzlyBears with types := [.creature,.battle]}
    let s := {live with cards := live.cards ++ [field hybrid .two,field forest .two]}
    s.assignBlocks book [⟨r 6,r 0⟩,⟨r 7,r 0⟩,⟨r 0,r 1⟩,⟨r 2,⟨0,1⟩⟩,⟨r 2,r 3⟩] = s ∧
    let main := {s with step := .postcombatMain}
    main.assignBlocks book [⟨r 2,r 0⟩] = main := by decide

theorem activation_and_recheck : (do
    let ready ← declare [⟨r 2,r 0⟩]
    guard ((play? book ready (.act .one (.activate (r 3) 0 [.object (r 4)]))).isNone &&
      (play? book {ready with step := .damage} activate).isNone)
    let stacked ← play? book ready activate
    let gone := {stacked with toCombatState := stacked.remove [r 2]}
    let done ← replay book gone (passes .one)
    return (done.resolutionPrompt.isNone && done.stack.isEmpty && done.wasBlocked (r 0), done.assignedBlocks)) =
    some (true,[]) := by decide

#guard (do
  let choosing ← pending
  let loaded ← (XMage.roundTripState choosing).toOption
  let next ← play? book loaded (.selectObject .one (r 1))
  return choosing == loaded && (← (XMage.roundTripState next).toOption) == next &&
    (play? book choosing (.selectObject .one (r 1))) == some next) == some true

end Qedh.Tests.AssignedBlocks
