import Qedh.Play
import Qedh.Cards

namespace Qedh.Tests.Counters
open Cards

private def r (slot : Nat) : Ref := ⟨slot,0⟩
private def bear (cs : List CounterKind := []) (as : List (Ability Text) := []) : Card Text :=
  {printed := {grizzlyBears with abilities := as}, owner := .one, place := .battlefield .one, counters := cs}
private def rule (rules : StaticRules) : Ability Text := .text (.staticRules rules)
private def watch (condition : Trigger) : Ability Text := .text (.triggered condition {})
private def events (s : State Text) := s.waiting.filterMap fun a => match a.origin with
  | .trigger _ e _ => some e | _ => none
private def stats (s : State Text) (i : Nat) := (s.board.lookup (r i)).bind Object.creatureStats
private def change (s : State Text) (reqs : List CounterRequest) := changeCounterBatch book s.board s reqs

theorem interchangeable (a b : List CounterKind) (k : CounterKind) (h : a.Perm b) :
    a.count k = b.count k := h.count_eq k

theorem power_and_hone :
    let gear : Card Text := {
      printed := {name := "Blade",types := [.artifact],subtypes := [.named "Equipment"]},
      owner := .one, place := .battlefield .one, counters := [.hone,.hone], attachment := some {target := .object (r 0)}}
    let s : State Text := {cards := [bear [.powerToughness (-1) 3],gear,
      {bear [.powerToughness 4 (-1)] with place := .graveyard}]}
    stats s 0 = some ⟨3,5⟩ ∧ stats s 2 = some ⟨6,1⟩ ∧
      stats (s.moveToTop (r 1) .exile) 0 = some ⟨1,5⟩ := by decide

theorem keyword_timestamps :
    let k := CounterKind.keyword .flying
    let silence : Effect Text := {layer := .ability, timestamp := 4, change := .setAbilities []}
    let s : State Text := {cards := [bear [k]], effects := [silence]}
    let grant := change s [⟨.object (r 0),k,1,some .one,true⟩]
    let remaining := change grant [⟨.object (r 0),k,-1,some .two,true⟩]
    let flying := fun (t : State Text) => (t.board.lookup (r 0)).any (·.values.face.keywords.contains .flying)
    flying s = false ∧ flying grant = true ∧ flying remaining = true ∧
      ((remaining.cards[0]?).bind (·.counterStamps.lookup k)) = some 5 := by decide

private def moving (s : State Text) (src dst : Ref) :=
  change s (moveCounterRequests book s s.board .two src dst .all)

theorem atomic_movement :
    let src := bear [.plusOne,.plusOne]
    let dst := bear [] [rule {counterRules := [⟨.thisObject,none,false,.multiplyPlacement 2⟩]}]
    let yes : State Text := {cards := [src,dst]}
    let no : State Text := {cards := [src,bear [] [rule {counterRules := [⟨.thisObject,none,false,.forbidPlacement⟩]}]]}
    let fixed : State Text := {cards := [bear [.plusOne] [rule {counterRules := [⟨.thisObject,none,false,.forbidRemoval⟩]}],dst]}
    let moved := moving yes (r 0) (r 1)
    moved.countersAt? (.object (r 0)) = some [] ∧
      moved.countersAt? (.object (r 1)) = some (List.replicate 4 .plusOne) ∧
      moving no (r 0) (r 1) = no ∧ moving fixed (r 0) (r 1) = fixed ∧
      moving yes (r 0) ⟨1,1⟩ = yes := by decide

theorem entry_placer_and_ordinal :
    let observes := watch (.counters .thisObject none (.reaches 2))
    let entrant := bear [] [rule {entersWith := [⟨.plusOne,3,.owner⟩,⟨.shield,2,.controller⟩]}, observes]
    let s : State Text := {cards := [{entrant with place := .hand}]}
    let entered := enterBattlefield book s (r 0) .two
    let dst := CounterHolder.object ⟨0,1⟩
    events entered = [.countersChanged ⟨dst,.plusOne,0,3,some .one⟩,.countersChanged ⟨dst,.shield,0,2,some .two⟩] ∧
      events (change entered [⟨dst,.plusOne,1,some .two,true⟩]) = events entered := by decide

theorem state_based_removals :
    let observe := watch (.counters .thisObject none .removed)
    let s : State Text := {cards := [bear [.plusOne,.plusOne,.minusOne,.time,.time] [.counterLimit .time 1, observe]]}
    (stateBasedRound s [] (book := book)).any (fun t =>
      t.countersAt? (.object (r 0)) == some [.plusOne,.time] && (events t).length == 3 && (pending t).isEmpty) = true := by decide

theorem finality_and_cessation :
    let s : State Text := {cards := [bear [.finality,.shield] [watch .selfDies,
      watch (.leavesBattlefield .any none),watch (.counters .thisObject none .removed)]]}
    let t := sacrificePermanents book s .one [r 0]
    (t.cards[0]?).map Card.place = some .exile ∧ t.countersAt? (.object ⟨0,1⟩) = some [] ∧
      events t = [.leftBattlefield (r 0) .exile [.finality,.shield]] := by decide

theorem stun_and_shield :
    let s : State Text := {cards := [{bear [.stun,.shield,.shield] [watch (.untaps .any)] with tapped := true}]}
    let attempt := untapObjects book s [r 0]
    let untapped := untapObjects book attempt [r 0]
    let damage := dealDamage book untapped [⟨r 0,untapped.board.lookup (r 0),.object (r 0),4,false⟩]
    let destroyed := destroyPermanent book damage (r 0)
    (attempt.cards[0]?).any Card.tapped = true ∧ events attempt = [] ∧ events untapped = [.untapped (r 0)] ∧
      (damage.cards[0]?).any (fun c => c.damage == 0 && c.counters == [.shield]) = true ∧
      (destroyed.cards[0]?).any (fun c => c.place == .battlefield .one && c.counters.isEmpty) = true ∧
      ((destroyPermanent book destroyed (r 0)).cards[0]?).map Card.place = some .graveyard := by decide

theorem poison_threshold :
    let s : State Text := {cards := [],playerCounters := ⟨List.replicate 9 .poison,[]⟩}
    s.poisoned .one = true ∧ s.poisoned .two = false ∧ pending s = [] ∧
      pending (change s [⟨.player .one,.poison,1,some .two,true⟩]) = [.lose .one] := by decide

theorem shield_unpreventable :
    let s : State Text := {cards := [bear [.shield]], damageRules := [
      {origin := r 0,controller := .one,rule := ⟨.cannotPrevent,{}⟩,duration := .untilEndOfTurn}]}
    let hit := dealDamage book s [⟨r 0,s.board.lookup (r 0),.object (r 0),3,false⟩]
    (hit.cards[0]?).any (fun c => c.counters.isEmpty && c.damage == 3) = true ∧
      pending hit = [.die (r 0) .lethalDamage] := by decide

theorem counterless_permanents :
    let permanent := fun t subs =>
      let f : Face Text := {name := "Permanent",types := [t],subtypes := subs}
      {bear with printed := f, protector := f.duelProtector? .one}
    let s : State Text := {cards := [permanent .planeswalker [],permanent .battle [.named "Siege"],permanent .battle []]}
    let triggered := fun ref => (⟨0,ref,0,none,.one,.trigger .selfEnters (.enteredBattlefield ref),.fixed {},[],none,[],none,[],[]⟩ : AbilityInstance Text)
    pending s = [.die (r 0) .zeroLoyalty,.die (r 1) .zeroDefense,.die (r 2) .zeroDefense] ∧
      pending {s with waiting := [triggered (r 1),triggered (r 2)]} = [.die (r 0) .zeroLoyalty,.die (r 2) .zeroDefense] ∧
      pending {s with stackAbilities := [⟨triggered (r 1),[],0⟩]} = [.die (r 0) .zeroLoyalty,.die (r 2) .zeroDefense] := by decide

theorem prohibited_state_based_removal :
    let cannot := rule {counterRules := [⟨.thisObject,none,false,.forbidRemoval⟩]}
    let s : State Text := {cards := [bear [.plusOne,.minusOne,.time] [cannot,.counterLimit .time 0]]}
    pending s book = [] ∧ Play.decision s book = .priority .one := by decide

private def transferBody (departed : Bool) := AbilityBody.withTarget creatureSlot fun dst =>
  [.copyCounters (if departed then .departed else .source) (.object dst) (.kind .plusOne)]
private def resolve (s : State Text) := replay book s [.act .one .pass,.act .two .pass]

theorem activated_sacrifice :
    let s : State Text := {cards := [bear [.plusOne,.plusOne,.shield]
      [.text (.activated {zoneCosts := [.source .sacrifice]} (transferBody false))],bear]}
    (do
      let paid ← play? book s (.act .one (.activate (r 0) 0 [.object (r 1)]))
      guard ((paid.cards[0]?).any (·.place == .graveyard))
      let t ← resolve paid
      return t.countersAt? (.object (r 1))) = some (some [.plusOne,.plusOne]) := by decide

theorem triggered_departure :
    let observer := bear [] [.text (.triggered (.leavesBattlefield .any (some .exile)) (transferBody true))]
    let s : State Text := {cards := [observer,bear [.finality,.plusOne,.shield]]}
    let left := sacrificePermanents book s .one [r 1]
    (do
      let stacked ← play? book left (.stackTriggers .one [.plain 0 [.object (r 0)]])
      let t ← resolve stacked
      return t.countersAt? (.object (r 0))) = some (some [.plusOne]) := by decide

end Qedh.Tests.Counters
