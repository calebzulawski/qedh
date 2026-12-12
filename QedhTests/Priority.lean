import Qedh.Examples
import QedhTests.XMage

namespace Qedh.Tests.Priority
open Cards

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot,generation⟩
private def card (face : Face Text) (place : Place) (p := Player.one) : Card Text :=
  {printed := face, place, owner := p}
private def spell (kind : CardType := .instant) : Face Text := {name := "Spell", types := [kind], cost := some {}}
private def source (abilities : List (Ability Text)) : Face Text := {name := "Source", types := [.artifact], abilities}
private def passes (p : Player) : List Move := [.act p .pass,.act p.opponent .pass]
private def at? (s : State Text) (slot : Nat) := (s.cards[slot]?).map Card.place
private def effect (n : Int) : AbilityBody := {instructions := [.changeLife .controller n]}
private def triggered (when_ : Trigger) (n : Int) : Ability Text := .text (.triggered when_ (effect n))

theorem continuous_board_at_every_window (s : State α) (window : Window) :
    ({s with window} : State α).board = s.board := rfl

theorem activation_requires_priority [DecidableEq α] {book : Rulebook α} {s : State α}
    (h : Legal book s p (.activate r' i ts)) : s.window = .priority p :=
  h.2.2.2.1

theorem nobody_has_priority_during_resolution [DecidableEq α] (s : State α) (h : s.window = .resolving) (p : Player) :
    s.priorityHolder? ≠ some p := fun granted => by
  have := (s.priorityHolder_iff p).mp granted
  simp [h] at this

theorem normal_and_granted_cast_timing :
    let grant (timing : CastTiming) := source [.text (.staticRules {castPermissions := [
      {condition := .inZone .spell (.ofActor .graveyard), timing}]})]
    let s (timing : CastTiming) : State Text := {cards := [card (grant timing) (.battlefield .one),
      card (spell .sorcery) .graveyard,card spell .hand]}
    let cast := Action.cast (r 1) []
    Legal book (s .normal) .one cast ∧
    ¬ Legal book {s .normal with step := .upkeep} .one cast ∧
    Legal book {s .withPriority with step := .upkeep} .one cast ∧
    ¬ Legal book {s .withPriority with window := .priority .two} .one cast ∧
    ¬ Legal book {s .withPriority with window := .turnAction} .one cast ∧
    ¬ Legal book {s .normal with window := .resolving} .one cast ∧
    Legal book {s .normal with active := .two, step := .endStep} .one (.cast (r 2) []) := by decide

theorem exceptional_cast_resumes_search :
    let pool := List.replicate 5 Mana.colorless ++ [.colored .green,.colored .green]
    let s := Examples.loneWurmSearch .two pool
    (play? book s (.act .two (.cast (r 0) []) {spent := pool})).map (fun t =>
      (t.window,t.priorityHolder?,at? t 0)) = some (.searching .two .two,none,some (.stack .two [])) := by decide

theorem untap_cost_before_priority :
    let face := source [.text (.activated {untapSource := true} {}),triggered (.untaps (.ref (r 0))) 1]
    let s : State Text := {cards := [{card face (.battlefield .two) .two with tapped := true}],window := .priority .two}
    (do
      let t ← play? book s (.act .two (.activate (r 0) 0 []))
      guard (Play.decision t == .triggers .two && t.priorityHolder?.isNone)
      let u ← play? book t (.stackTriggers .two [.plain 1 []])
      return (u.priorityHolder?,u.stack.map StackObject.id)) = some (some .two,[.ability 1,.ability 0]) := by decide

private def watches : State Text := {cards := [
  {card (source [triggered (.begins .controller (.phase .beginning)) 1,
     triggered (.untaps (.ref (r 0))) 2,triggered (.begins .controller (.step .upkeep)) 4]) (.battlefield .one)
    with tapped := true},
  card (source [triggered (.begins .opponents (.step .upkeep)) (-8)]) (.battlefield .two) .two]}

theorem untap_upkeep_before_priority :
    let start := enterUntap watches .one 3
    (do
      guard (start.priorityHolder?.isNone && (play? book start (.act .one .pass)).isNone)
      let s ← play? book start .finishUntap
      guard (s.waiting.map AbilityInstance.id == [0,1,2,3] && s.priorityHolder?.isNone)
      guard (!isLegal book s .one .pass && (play? book s (.stackTriggers .two [.plain 3 []])).isNone)
      let t ← play? book s (.stackTriggers .one [.plain 2 [],.plain 0 [],.plain 1 []])
      guard (Play.decision t == .triggers .two)
      let ready ← play? book t (.stackTriggers .two [.plain 3 []])
      guard (ready.priorityHolder? == some .one && ready.stack.map StackObject.id ==
        [.ability 3,.ability 1,.ability 0,.ability 2])
      let done ← replay book ready (List.flatten (List.replicate 4 (passes .one)))
      return (done.life,done.step,done.priorityHolder?)) = some (⟨27,12⟩,.upkeep,some .one) := by decide

/-- CR 502.3. An optional land can use a shared allowance even if another
land would normally have to untap. A stun counter replaces only a chosen
untap. The other player's next-untap restriction survives both answers. -/
theorem simultaneous_untap_choice :
    let lands := ObjectFilter.hasType .land
    let cap : StaticUntapRule := {objects := lands, adjustment := .atMost 1, sourceCondition := .neg .tapped}
    let face := source [.text (.staticRules {untapRules := [cap]})]
    let other : List UntapRule := [⟨lands, .atMost 0⟩]
    let tapped := {card forest (.battlefield .one) with tapped := true}
    let initial : State Text := {
      cards := [card face (.battlefield .one), {tapped with counters := [.stun]}, tapped]
      nextUntapRules := ⟨[⟨.ref (r 2), .optional⟩], other⟩}
    let s := beginTurn initial .one 3 book
    let offered : UntapOffer := ⟨[r 1], [r 2], [([r 1, r 2], 1)]⟩
    (do
      guard (Play.decision s book == .chooseUntap .one offered && (play? book s .finishUntap).isNone)
      guard ([[], [r 1, r 2], [r 2, r 2], [r 1 1]].all fun rs => (play? book s (.chooseUntap .one rs)).isNone)
      guard ((play? book s (.chooseUntap .two [r 1])).isNone)
      let first ← play? book s (.chooseUntap .one [r 1])
      let second ← play? book s (.chooseUntap .one [r 2])
      let land ← first.board.lookup (r 1)
      let stayed ← second.board.lookup (r 1)
      let untapped ← second.board.lookup (r 2)
      return first.step == .upkeep && land.card.tapped && land.card.counters.isEmpty &&
        stayed.card.counters == [.stun] && !untapped.card.tapped && second.nextUntapRules == ⟨[], other⟩) =
    some true := by decide +kernel

theorem draw_before_priority :
    let s : State Text := {step := .upkeep, turn := 3, cards := [card spell .library,
      card (source [triggered (.begins .everyone (.step .draw)) 1]) (.battlefield .one)]}
    let next := advanceStep s book
    next.step = .draw ∧ at? next 0 = some .hand ∧ Play.decision next = .triggers .one ∧
    ¬ Legal book next .one .pass ∧
    (advanceStep {s with turn := 1} book).waiting = [] := by decide

theorem end_step_does_not_restart :
    let f := source [triggered (.begins .everyone (.phase .ending)) 1]
    let s : State Text := {step := .postcombatMain, cards := [card f .hand]}
    (do
      let ended ← replay book s (passes .one)
      guard (ended.step == .endStep && ended.priorityHolder? == some .one)
      let entered ← enterBattlefield? book ended (r 0) .one
      guard (entered.waiting.isEmpty)
      let later := advanceStep {entered with active := .two, step := .postcombatMain, turn := 2} book
      return (later.step, Play.decision later)) = some (.endStep,.triggers .one) := by decide

theorem sacrifice_uses_controller_and_owner :
    let f := source [triggered .selfDies 1,.keyword .indestructible]
    let s : State Text := {cards := [card f (.battlefield .one) .two,card f (.battlefield .two) .two,card f .hand]}
    let next := sacrificePermanents book s .one [r 0,r 0,r 1,r 2]
    at? next 0 = some .graveyard ∧ (next.cards[0]?).map Card.owner = some .two ∧
    at? next 1 = some (.battlefield .two) ∧ at? next 2 = some .hand ∧
    next.waiting.map AbilityInstance.controller = [.one] := by decide

theorem cleanup_trigger_and_repeat :
    let s : State Text := {cards := [card (source [triggered (.begins .controller (.step .cleanup)) 1])
      (.battlefield .one)],step := .endStep}
    (do
      let first ← replay book s (passes .one)
      guard (first.step == .cleanup && Play.decision first == .triggers .one)
      let stacked ← play? book first (.stackTriggers .one [.plain 0 []])
      let again ← replay book stacked (passes .one ++ passes .one)
      return (again.turn, again.step,again.life .one,again.waiting.map AbilityInstance.id)) =
      some (1,.cleanup,21,[1]) := by decide

theorem pass_announces_before_emptying :
    let green := Mana.colored .green
    let s : State Text := {cards := [], mana := ⟨[green],[.colorless]⟩}
    (do
      let (a,t) ← (Play.passWithAnnouncement book s .one).toOption
      let (b,u) ← (Play.passWithAnnouncement book t .two).toOption
      return (a.announcedMana == [green] && a.result == .transfer .two &&
        b.announcedMana == [.colorless] && b.result == .endStep .precombatMain &&
        u.mana == .both [] && u.step == .beginCombat)) = some true := by decide

theorem mana_payment_announcement :
    let s : State Text := {cards := [], mana := ⟨[.colored .red,.colored .green],[]⟩, window := .manaPayment .one}
    (payManaReporting book s .one {generic := 1} {spent := [.colored .red]}).map Prod.fst =
      some ⟨.one,[.colored .red],[.colored .green]⟩ := by decide

theorem response_order :
    let s : State Text := {cards := [card spell (.stack .one),card spell .hand .two,
      card (source [.text (.activated {} {})]) (.battlefield .one)],window := .priority .two, passed := true}
    let cast := Move.act .two (.cast (r 1) [])
    (do
      let first ← Play.response? book s cast
      let after ← replay book s [cast,.act .two .pass]
      let activate := Move.act .one (.activate (r 2) 0 [])
      let second ← Play.response? book after activate
      let stacked ← play? book after activate
      guard (!stacked.passed && stacked.priorityHolder? == some .one)
      let t ← replay book stacked (passes .one)
      return (first,second,t.stack.map StackObject.id,t.priorityHolder?)) =
      some (⟨.two,.spell (r 1 1),[.spell (r 0)]⟩,
        ⟨.one,.ability 0,[.spell (r 1 1),.spell (r 0)]⟩,[.spell (r 1 1),.spell (r 0)],some .one) := by decide

theorem priority_after_resolving (active : Player) :
    let other := active.opponent
    let s : State Text := {active, window := .priority other, passed := true, cards := [card spell .hand other,
      card (source [.text (.activated {} {})]) (.battlefield other) other]}
    let holds := fun (t : State Text) => (t.priorityHolder?,t.passed)
    (do
      let cast ← play? book s (.act other (.cast (r 0) []))
      let activate ← play? book cast (.act other (.activate (r 1) 0 []))
      let abilityDone ← replay book activate (passes other)
      let spellDone ← replay book abilityDone (passes active)
      return ([cast,activate,abilityDone,spellDone].map holds,spellDone.stack.isEmpty)) =
      some ([(some other,false),(some other,false),(some active,false),(some active,false)],true) := by
  cases active <;> decide

private def named (name : String) : Face Text :=
  (XMage.catalog.find? (·.name == name)).getD spell
private def leak : State Text := {
  cards := [{card (spell .sorcery) (.stack .two) .two with position := 1},
    card (named "Mana Leak") (.stack .one [.object (r 0)]),
    card (named "Manabarbs") (.battlefield .one)] ++ List.replicate 3 (card forest (.battlefield .two) .two)}
private def three : Payment :=
  {taps := [3,4,5].map (fun i => (r i,.colored .green)),spent := List.replicate 3 (.colored .green)}

theorem mana_during_resolution :
    (do
      let prompt ← replay book leak (passes .one)
      guard (Play.decision prompt == .payMana .two {generic := 3} && prompt.priorityHolder?.isNone)
      guard ((play? book prompt (.act .two .pass)).isNone && (play? book prompt (.answerManaPayment .one none)).isNone)
      guard ((play? book prompt (.answerManaPayment .two (some {}))).isNone)
      let countered ← play? book prompt (.answerManaPayment .two none)
      guard (at? countered 0 == some .graveyard && countered.stack.isEmpty)
      let paid ← play? book prompt (.answerManaPayment .two (some three))
      guard (at? paid 1 == some .graveyard && paid.stack.map StackObject.id == [.spell (r 0)])
      guard (paid.waiting.length == 3 && paid.life .two == 20 && Play.decision paid == .triggers .one)
      let stacked ← play? book paid (.stackTriggers .one [.plain 0 [],.plain 1 [],.plain 2 []])
      let done ← replay book stacked ((List.replicate 3 (passes .one)).flatten)
      return (done.life .two,done.priorityHolder?,done.stack.map StackObject.id)) =
      some (17,some .one,[.spell (r 0)]) := by decide +kernel

theorem payment_restores_continuation :
    let ops : List (Instruction []) := [.sequence (.ifPaysMana .controller {} (.changeLife .controller 2) .nothing)
      (.changeLife .controller 3),.changeLife .controller 5]
    let f := {spell with abilities := [.text (.spell {instructions := ops})]}
    let s : State Text := {cards := [card f (.stack .one)]}
    (do
      let prompt ← replay book s (passes .one)
      let paid ← play? book prompt (.answerManaPayment .one (some {}))
      let declined ← play? book prompt (.answerManaPayment .one none)
      return (prompt.life .one,paid.life .one,declined.life .one)) = some (20,30,28) := by decide

private def paymentSnapshotResumes : Option Bool := do
    let prompt ← replay book leak (passes .one)
    let saved ← (XMage.decodeState (Lean.toJson prompt)).toOption
    guard (saved == prompt)
    return (play? book saved (.answerManaPayment .two (some three))).isSome

#guard paymentSnapshotResumes == some true

private def teams : Seating Nat := ⟨⟨0,some 0⟩,⟨1,some 0⟩,[⟨2,some 1⟩,⟨3,some 1⟩],by decide⟩
theorem shared_team_priority :
    (do
      let a := teams.priorityRound true 1
      guard (a.holders == [0,1] && (a.pass? [1]).isNone && (a.act? 2).isNone)
      let b ← a.pass? [1,0]
      guard (b.holders == [2,3])
      let restart ← b.act? 3
      guard (restart.remaining == [.team 1,.team 0])
      let done ← b.pass? [2,3]
      return done.remaining.isEmpty) = some true := by decide

theorem shared_pass_outcomes :
    let pools : List (Nat × List Mana) := [(0,[.colorless]),(2,[.colored .red])]
    let stack : List Nat := [5,6]
    let round := teams.priorityRound true 3
    (do
      let first ← round.passWithAnnouncements? [2,3] pools .upkeep stack
      guard (first.announcements == [(2,[.colored .red]),(3,[])] && first.result == .transfer (.team 0))
      let resolve ← first.round.passWithAnnouncements? [1,0] pools .upkeep stack
      guard (resolve.announcements == [(0,[.colorless]),(1,[])] && resolve.result == .resolve 5)
      let advance ← first.round.passWithAnnouncements? [0,1] pools .upkeep ([] : List Nat)
      return advance.result) = some (.endStep .upkeep) := by decide

end Qedh.Tests.Priority
