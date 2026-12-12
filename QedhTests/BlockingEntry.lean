import QedhTests.XMage.Snapshot

namespace Qedh.Tests.BlockingEntry
open Cards

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot,generation⟩
private def card (face : Face Text) (p : Player) (place : Place) : Card Text := {printed := face,owner := p,place}
private def field (face : Face Text) (p : Player) := card face p (.battlefield p)
private def passes (p : Player) : List Move := [.act p .pass, .act p.opponent .pass]
private def flier : Face Text := {grizzlyBears with abilities := [.keyword .flying,.keyword .menace]}
private def spell (op : Instruction []) : Face Text where
  name := "Entry"
  types := [.instant]
  cost := some {}
  abilities := [.text (.spell {instructions := [op,.adjustLife .controller .gain (.constant 1)]})]
private def position (f : Face Text) (who : Player) (attacker : Option (ObjectOperand [])) : State Text :=
  {cards := [field flier .one, field grizzlyBears .one, card f .two .hand,
      card (spell (.putBlocking (.specific (r 2)) (.specified who) attacker true)) .two .hand],
   attackers := [r 0,r 1], step := .blockers, window := .priority .two}
private def enter (s : State Text) := replay book s ([.act .two (.cast (r 3) [])] ++ passes .two)

theorem choose_then_assign_damage : (do
    let first ← enter (position primalClay .two none)
    let .chooseEntryForm .two _ := Play.decision first book | none
    let pending ← play? book first (.chooseEntryForm .two 0)
    guard (Play.decision pending book == .chooseEntryAttacker .two (r 2 1) [r 0,r 1] &&
      pending.cards[2]?.any (·.place == .hand) && pending.life.two == 20)
    guard ((play? book pending (.chooseEntryAttacker .one (r 0))).isNone &&
      (play? book pending (.chooseEntryAttacker .two (r 2))).isNone)
    let st ← play? book pending (.chooseEntryAttacker .two (r 0))
    let pair := Block.mk (r 2 1) (r 0)
    guard (st.enteringBlocks == [pair] && st.isBlockingAlone pair.blocker && !st.blocksAlone pair.blocker &&
      st.cards[2]?.any (·.tapped) && !canBlock st st.board pair && st.life.two == 21)
    let damage ← replay book st (passes .one)
    let hits ← forcedDamage? damage
    let result ← play? book damage (.act .one (.damage hits))
    return (hits, result.cards[0]?.map Card.damage, result.cards[2]?.map Card.damage, result.life.two)) =
    some ([⟨r 0,.object (r 2 1),2⟩,⟨r 1,.player .two,2⟩],some 3,some 2,19) := by decide

private def withoutBlock (s : State Text) (p : Player) : Bool :=
  (enter s).any fun next => next.enteringBlocks.isEmpty && next.resolutionPrompt.isNone &&
    next.cards[2]?.any (·.place == .battlefield p) && next.life.two == 21

/-- CR 509.1h and 510.1b/d give independent instructions to each side.
A prior entrant still assigns damage to its attacker. An empty declaration
makes that attacker unblocked, so its own damage goes to the defender. -/
theorem entry_before_declaration : (do
    let s := position grizzlyBears .two (some (.specific (r 0)))
    let entered ← enter {s with step := .attackers}
    let damage ← replay book entered (passes .one ++ [.act .two (.block [])] ++ passes .one)
    let hits ← forcedDamage? damage
    guard (damage.currentBlocks == [⟨r 2 1,r 0⟩] && damage.blockStatus? (r 0) == some .unblocked &&
      !attackerDamageOK damage damage.board (r 0) [⟨r 0,.object (r 2 1),2⟩])
    let dealt ← play? book damage (.act .one (.damage hits))
    return (hits, dealt.cards[0]?.map Card.damage, dealt.cards[2]?.map Card.damage, dealt.life.two)) =
    some ([⟨r 0,.player .two,2⟩,⟨r 1,.player .two,2⟩],some 2,some 0,17) := by decide +kernel

/-- CR 509.4b. This characterizes every permissible choice from the
combatants and the attack's actual destination alone. -/
theorem eligibility_iff (s : State α) (board : Board α) (blocker attacker : Ref) :
    attacker ∈ s.entryBlockOptions board blocker .choose ↔
      s.step.phase = .combat ∧ (combatant board s.active.opponent blocker).isSome = true ∧
      attacker ∈ s.attackingCreatures ∧ (combatant board s.active attacker).isSome = true ∧
      (defendingTarget s board attacker).bind (Target.defendingPlayer? board) = some s.active.opponent := by
  cases h : combatant board s.active.opponent blocker <;>
    by_cases phase : s.step.phase = .combat <;>
    simp [State.entryBlockOptions, h, phase]

/-- A specified request can only narrow the ordinary choices, including
when its operand has disappeared. -/
theorem specified_options (s : State α) (board : Board α) (entrant : Ref) (target : Option Ref) :
    s.entryBlockOptions board entrant (.specified target) =
      target.toList.filter (s.entryBlockOptions board entrant .choose).contains := by
  cases target <;> simp [State.entryBlockOptions] <;> split <;> simp_all

/-- A specified missing generation, a nonattacker, an absent defender and the wrong
controller all leave the card in play. An unspecified request with no option also completes. -/
theorem invalid_block_still_enters :
    let fixed := fun f p a => position f p (some (.specific a))
    withoutBlock (fixed grizzlyBears .two (r 0 1)) .two &&
    withoutBlock {fixed grizzlyBears .two (r 1) with attackers := [r 0]} .two &&
    withoutBlock {fixed grizzlyBears .two (r 0) with attackedPermanents := [⟨r 0,r 8,true⟩]} .two &&
    withoutBlock (fixed grizzlyBears .one (r 0)) .one &&
    withoutBlock (fixed forest .two (r 0)) .two &&
    withoutBlock (fixed {grizzlyBears with types := [.creature,.battle]} .two (r 0)) .two &&
    withoutBlock {position grizzlyBears .two none with attackers := []} .two := by decide

/-- The same entry rule uses a planeswalker's controller and a battle's protector. -/
theorem permanent_defenders :
    let s := position grizzlyBears .two (some (.specific (r 0)))
    let enters := fun (d : Card Text) =>
      (enter {s with cards := s.cards ++ [d], attackedPermanents := [⟨r 0,r 4,false⟩]}).any
        (fun st => st.currentBlocks == [⟨r 2 1,r 0⟩])
    enters {field {name := "Walker",types := [.planeswalker]} .two with counters := [.loyalty]} &&
    enters {field {name := "Siege",types := [.battle],subtypes := [.classified .battle "Siege"]} .one with protector := some .two,counters := [.defense]} := by decide

private def witness : Face Text :=
  let trigger := Trigger.blocking {kinds := [.blocks,.blocksCreature,.becomesBlocked,.blockedByCreature]}
  {name := "Observer", types := [.enchantment], abilities := [.text (.triggered trigger {})]}

private def occurrences (s : State Text) := s.waiting.filterMap fun a => match a.origin with
  | .trigger _ (.blocking fact) _ => some fact | _ => none

/-- A normal declaration after an earlier entrant produces the new pair and
the declaring creature's own triggers. The attacker's blocked status persists. -/
theorem declaration_after_entry : (do
    let s := position grizzlyBears .two (some (.specific (r 0)))
    let creatures := s.cards.set 0 (field grizzlyBears .one) ++ [field grizzlyBears .two,field witness .one]
    let early ← enter {s with cards := creatures, step := .attackers}
    let [arrival] := early.waiting | none
    guard (occurrences early == [.blockedByCreature ⟨r 2 1,r 0⟩])
    let blockers ← replay book early ([.stackTriggers .one [.plain arrival.id []]] ++ passes .one ++ passes .one)
    let pair := Block.mk (r 4) (r 0)
    let declared ← play? book blockers (.act .two (.block [pair]))
    return (occurrences declared, declared.currentBlocks, declared.blocksAlone (r 4), declared.isBlockingAlone (r 4))) =
    some ([.blocks (r 4),.blocksCreature ⟨r 4,r 0⟩,.blockedByCreature ⟨r 4,r 0⟩],
      [⟨r 4,r 0⟩,⟨r 2 1,r 0⟩],true,false) := by decide

private def doubled : State Text :=
  let token : TokenSpec := {stats := some ⟨1,1⟩}
  let doubler : Face Text := {name := "Doubler", types := [.enchantment], abilities := [
    .text (.staticRules {tokenReplacements := [{affects := .controller, matching := .any, change := .copies 2}]})]}
  {cards := [field grizzlyBears .one,field flier .one,field witness .one,
    card (spell (.createBlockingTokens .controller token 1)) .two .hand,field doubler .two],
   attackers := [r 0,r 1],step := .blockers,window := .priority .two}

private def waitingForSecond : Option (State Text) := do
  let first ← enter doubled
  guard (Play.decision first book == .chooseEntryAttacker .two (r 5) [r 0,r 1])
  play? book first (.chooseEntryAttacker .two (r 0))

/-- Both copies choose before either enters. Only attackers that were unblocked
at entry generate a role event. Each token generates one pair event. -/
theorem simultaneous_blocking_tokens : (do
    let second ← waitingForSecond
    guard (Play.decision second book == .chooseEntryAttacker .two (r 6) [r 0,r 1] &&
      second.cards.length == 5 && second.enteringBlocks.isEmpty && second.waiting.isEmpty && second.life.two == 20)
    let together ← play? book second (.chooseEntryAttacker .two (r 0))
    let apart ← play? book second (.chooseEntryAttacker .two (r 1))
    let first := Block.mk (r 5) (r 0)
    guard (together.currentBlocks == [first,⟨r 6,r 0⟩] && together.declaredBlockers.isEmpty &&
      apart.currentBlocks == [first,⟨r 6,r 1⟩] && apart.life.two == 21)
    return (occurrences together, occurrences apart)) =
    some ([.becomesBlocked (r 0),.blockedByCreature ⟨r 5,r 0⟩,.blockedByCreature ⟨r 6,r 0⟩],
      [.becomesBlocked (r 0),.becomesBlocked (r 1),.blockedByCreature ⟨r 5,r 0⟩,.blockedByCreature ⟨r 6,r 1⟩]) := by decide

/-- A later entry still creates its pair event. Removing every blocker
keeps the attacker blocked, including when all of them entered by effect. -/
theorem already_blocked : (do
    let st ← enter {doubled with blockedByEffects := [r 0]}
    let second ← play? book st (.chooseEntryAttacker .two (r 0))
    let joined ← play? book second (.chooseEntryAttacker .two (r 0))
    let gone := {joined with toCombatState := joined.remove [r 5,r 6]}
    return (occurrences joined, gone.blockStatus? (r 0), gone.currentBlocks)) =
    some ([.blockedByCreature ⟨r 5,r 0⟩,.blockedByCreature ⟨r 6,r 0⟩],some .blocked,[]) := by decide

/-- When two replacements compete, the entry instruction survives the
replacement decision. A substitution with a noncreature still creates
the artifacts. Neither enters combat. -/
theorem replacement_then_entry : (do
    let artifact : TokenSpec := {types := [.artifact]}
    let rule : Face Text := {name := "Substitute",types := [.enchantment],abilities := [
      .text (.staticRules {tokenReplacements := [{affects := .controller, matching := .any, change := .substitute [artifact]}]})]}
    let pending ← enter {doubled with cards := doubled.cards ++ [field rule .two]}
    let .chooseTokenReplacement .two choices := Play.decision pending book | none
    let id : ReplacementRuleId := ⟨r 5,0,0⟩
    guard (choices.contains id && pending.tokenChoice.any (·.plan.combat == .blocking .choose) &&
      pending.cards.length == 6 && pending.life.two == 20)
    let done ← play? book pending (.chooseTokenReplacement .two id)
    return (done.enteringBlocks.isEmpty && done.waiting.isEmpty && done.resolutionPrompt.isNone &&
      [r 6,r 7].all (fun ref => (done.board.lookup ref).any (fun o => o.card.isToken && o.values.face.types == [.artifact])),
      done.cards.length, done.life.two)) = some (true,8,21) := by decide +kernel

/-- Bushido on an unblocked attacker triggers when the entrant blocks it.
The same printed ability on the entrant never triggers from this entry. -/
theorem bushido_on_entry : (do
    let samurai : Face Text := {grizzlyBears with abilities := [.keyword (.bushido 2)]}
    let s := position samurai .two (some (.specific (r 0)))
    let joined ← enter {s with cards := s.cards.set 0 (field samurai .one)}
    let [ability] := joined.waiting | none
    guard (ability.source == r 0 && ability.controller == .one)
    let boosted ← replay book joined ([.stackTriggers .one [.plain ability.id []]] ++ passes .one)
    return ((boosted.board.lookup (r 0)).bind (·.creatureStats),
      (boosted.board.lookup (r 2 1)).bind (·.creatureStats))) = some (some ⟨4,4⟩,some ⟨2,2⟩) := by decide +kernel

private def foliage : State Text :=
  {cards := [field flier .one,field grizzlyBears .one,
      {field {name := "Walker",types := [.planeswalker]} .two with counters := List.replicate 3 .loyalty},
      card flashFoliage .two .hand, card forest .two .library],
   attackers := [r 0,r 1], attackedPermanents := [⟨r 1,r 2,false⟩],
   mana := ⟨[],List.replicate 3 (.colored .green)⟩, step := .blockers,window := .priority .two}

/-- Flash Foliage distinguishes a creature attacking the caster from one
attacking their planeswalker. It creates the specified blocking Saproling and draws. -/
theorem flash_foliage : (do
    let cast := fun t => Move.act .two (.cast (r 3) [.object t]) {spent := List.replicate 3 (.colored .green)}
    guard ((play? book {foliage with step := .attackers} (cast (r 0))).isNone &&
      (play? book foliage (cast (r 1))).isNone)
    let next ← replay book foliage ([cast (r 0)] ++ passes .two)
    let token ← next.board.lookup (r 5)
    let pair := Block.mk token.ref (r 0)
    return (token.card.isToken && token.values.face.hasName "Saproling Token" && !canBlock next next.board pair,
      next.currentBlocks, next.cards[4]?.map Card.place)) = some (true,[⟨r 5,r 0⟩],some .hand) := by decide

/-- When the original target stops attacking the caster before resolution,
target legality is checked again. The spell creates no token and draws no card. -/
theorem foliage_rechecks_defender : (do
    let paid : Payment := {spent := List.replicate 3 (.colored .green)}
    let cast ← play? book foliage (.act .two (.cast (r 3) [.object (r 0)]) paid)
    let redirected := {cast with toCombatState := cast.withDefender (r 0) (.object (r 2))}
    let done ← replay book redirected (passes .two)
    return (done.cards.length, done.enteringBlocks, done.cards[4]?.map Card.place, done.stack.isEmpty)) =
    some (5,[],some .library,true) := by decide

#guard (do
  let pending ← waitingForSecond
  let loaded ← (XMage.roundTripState pending).toOption
  let move := Move.chooseEntryAttacker .two (r 1)
  return loaded == pending && (play? book loaded move).isSome && play? book loaded move == play? book pending move) == some true

-- Earlier saved games carried an attachment request alone while choosing
-- token forms. Loading one preserves the host without adding a combat role.
#guard (do
  let host := EntryAttachment.specified (some (.object (r 0)))
  let choice := EntryFormUse.tokens ([] : List (Card Text)) 0 {attachment := host}
  let j := Lean.toJson choice
  let fields ← (j.getObjVal? "tokens").toOption
  let obj ← fields.getObj?.toOption
  let old := j.setObjVal! "tokens" ((Lean.Json.obj (obj.erase "plan")).setObjVal! "attachment" (Lean.toJson host))
  return (← (Lean.fromJson? (α := EntryFormUse Text) old).toOption) == choice) == some true

#guard (Lean.fromJson? (α := TargetSlot) (Lean.Json.mkObj [("attackingCreature",
  Lean.Json.mkObj [("status", Lean.toJson BlockStatus.unblocked)])])).toOption == some (.attackingCreature (some .unblocked))

end Qedh.Tests.BlockingEntry
