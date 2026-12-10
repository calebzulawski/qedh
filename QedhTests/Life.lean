import Qedh.Play
import Qedh.Cards
import Qedh.Rules.CR103Start

import Qedh.Rules.CR704DestructionProofs

namespace Qedh.Tests.Life
open Cards

private def giants : Seating Nat :=
  ⟨⟨0,some 1⟩,⟨1,some 1⟩,[⟨2,some 2⟩,⟨3,some 2⟩],by decide⟩

theorem individual_openings [DecidableEq ι] (seats : Seating ι) :
    seats.openingLife? .ordinary = some (seats.players.map fun p => ⟨[p],20⟩) ∧
    seats.openingLife? .commander = some (seats.players.map fun p => ⟨[p],40⟩) ∧
    seats.openingLife? .brawl = some (seats.players.map fun p => ⟨[p],if seats.multiplayer then 30 else 25⟩) :=
  ⟨rfl,rfl,rfl⟩

theorem opening_totals :
    duelSeating.openingLife? .ordinary = some [⟨[.one],20⟩,⟨[.two],20⟩] ∧
    (OpeningRules.forDuel? (.vanguard [(.two,-2),(.one,3)])).map
      (fun r => (r.one.life,r.two.life)) = some (23,18) ∧
    (OpeningRules.forDuel? .commander).map (fun r => (r.one.life,r.two.life)) = some (40,40) ∧
    (OpeningRules.forDuel? .brawl).map (fun r => (r.one.life,r.two.freeMulligans)) = some (25,1) ∧
    (giants.openingLife? .brawl).map (List.map LifePool.balance) = some [30,30,30,30] ∧
    (giants.openingLife? (.archenemy 2)).map (List.map LifePool.balance) = some [20,20,40,20] ∧
    giants.openingLife? (.archenemy 2 true) = some [⟨[2],60⟩,⟨[0,1,3],60⟩] := by decide +kernel

theorem giant_opening :
    giants.openingLife? .giant = some [⟨[0,1],30⟩,⟨[2,3],30⟩] ∧
    duelSeating.openingLife? .giant = none ∧
    (⟨⟨0,some 1⟩,⟨1,some 1⟩,[⟨2,some 1⟩,⟨3,some 2⟩,⟨4,some 2⟩,⟨5,some 2⟩],by decide⟩ :
      Seating Nat).openingLife? .giant = some [⟨[0,1,2],45⟩,⟨[3,4,5],45⟩] := by decide +kernel

theorem zero_payments [DecidableEq α] [DecidableEq ι] (book : Rulebook α) (s : State α) (p : Player)
    (pool : LifePool ι) (payments : List (ι × Nat)) (restrictions)
    (members : payments.all (fun entry => pool.members.contains entry.1) = true)
    (zero : (payments.map Prod.snd).sum = 0) :
    payLife? book s p 0 = some s ∧ pool.pay? payments restrictions = some pool :=
  ⟨payLife_zero book s p, pool.zero_payment payments restrictions members zero⟩

theorem simultaneous_payments :
    let team : LifePool Nat := ⟨[0,1],7⟩
    team.pay? [(0,4),(1,4)] = none ∧
    team.pay? [(1,3),(0,4)] = some ⟨[0,1],0⟩ ∧
    team.pay? [(0,1)] [(1,.lose)] = none ∧
    team.pay? [(0,1)] [(1,.pay)] = some ⟨[0,1],6⟩ ∧
    team.pay? [(2,0)] = none ∧
    ({team with balance := -1}.pay? [(0,0),(1,0)] [(0,.lose),(1,.pay)]) = some ⟨[0,1],-1⟩ := by decide +kernel

theorem shared_changes :
    let a : LifePool Nat := ⟨[0,1],14⟩
    let b : LifePool Nat := ⟨[2,3],8⟩
    a.balanceFor? 1 = some 14 ∧ a.balanceFor? 2 = none ∧
    a.change? 0 (-3) = some ⟨[0,1],11⟩ ∧ a.change? 0 4 [(1,.gain)] = some a ∧
    a.setOne? [(0,7),(1,4)] 1 = some ⟨[0,1],4⟩ ∧ a.setOne? [(0,7)] 1 = none ∧
    LifePool.redistribute? [a,b] [(0,8),(2,14)] = some [⟨[0,1],8⟩,⟨[2,3],14⟩] ∧
    LifePool.redistribute? [a,b] [(0,8),(2,14)] [(1,.lose)] = none ∧
    LifePool.redistribute? [a,b] [(0,14),(1,14)] = none := by decide +kernel

private def permanent (abilities : List (Ability Text)) : Card Text :=
  {printed := {grizzlyBears with abilities}, owner := .one, place := .battlefield .one}

/-- The worked example under CR 603.4 checks forty life at the start of
upkeep and again as the ability resolves. The two activations permit
responses that cross the threshold and remove the source. -/
theorem intervening_if_at_upkeep : (do
    let test : RuleCondition [] := .atLeast (.lifeTotal .controller) (.constant 40)
    let event := Trigger.begins .controller (.step .upkeep)
    let source := permanent [
      .text (.triggered event {instructions := [.winGame .controller]} (some test)),
      .text (.activated {life := 1} {}),
      .text (.activated {zoneCosts := [.source .sacrifice]} {instructions := [.changeLife .controller 1]})]
    let upkeep := fun life => beginUpkeep book ({cards := [source], life := ⟨life,20⟩} : State Text)
    let pass := [Move.act .one .pass, .act .two .pass]
    let low := upkeep 39
    guard (low.waiting.isEmpty && low.nextAbilityId == 0)
    let late ← replay book low ([.act .one (.activate ⟨0,0⟩ 2 [])] ++ pass)
    guard (late.life.one == 40 && late.waiting.isEmpty && late.outcome.isNone)
    let onStack ← play? book (upkeep 40) (.stackTriggers .one [.plain 0 []])
    let original ← onStack.stackAbilities.head?
    guard (original.ability.origin == .trigger event (.stepBegan .one .upkeep) (some test))
    let won ← replay book onStack pass
    let below ← replay book onStack ([.act .one (.activate ⟨0,0⟩ 1 [])] ++ pass)
    let removed ← replay book below pass
    let restored ← replay book below ([.act .one (.activate ⟨0,0⟩ 2 [])] ++ pass ++ pass)
    return won.outcome == some (.winner .one) && removed.life.one == 39 &&
      removed.stack.isEmpty && removed.outcome.isNone && restored.life.one == 40 &&
      (restored.cards[0]?).any (·.place == .graveyard) && restored.outcome == some (.winner .one)) =
    some true := by decide +kernel

/-- CR 603.4–5. Paying an optional cost can make the intervening clause
false during resolution. A resumed instruction still completes. -/
theorem condition_before_optional_payment : (do
    let test : RuleCondition [] := .atLeast (.lifeTotal .controller) (.constant 20)
    let pay : Instruction [] := .ifPaysCost .controller .optional (.resources {life := 1})
      (.givePlayerCounters .controller .energy 1) .nothing
    let body : AbilityBody := {instructions := [pay, .givePlayerCounters .controller .ticket 1]}
    let src := permanent [.text (.triggered (.begins .controller (.step .upkeep)) body (some test))]
    let s := beginUpkeep book ({cards := [src]} : State Text)
    let prompt ← replay book s [.stackTriggers .one [.plain 0 []], .act .one .pass, .act .two .pass]
    let yes ← play? book prompt (.answerCost .one (some {}))
    let no_ ← play? book prompt (.answerCost .one none)
    return yes.stack.isEmpty && yes.life.one == 19 && yes.playerCounters.one.contains .energy &&
      yes.playerCounters.one.contains .ticket && no_.life.one == 20 && no_.playerCounters.one == [.ticket]) =
    some true := by decide +kernel

private def observer : Card Text := permanent [
  .text (.triggered (.gainsLife .everyone) {}), .text (.triggered (.losesLife .everyone) {})]
private def events (s : State Text) := s.waiting.filterMap fun a => match a.origin with
  | .trigger _ e _ => some e | _ => none

private def gainRule (factor : Nat) := permanent [
  .text (.staticRules {lifeGainMultipliers := [(.controller,factor)]})]
private def forbid (rule : LifeRestriction) := permanent [
  .text (.staticRules {lifeRestrictions := [(.controller,rule)]})]

theorem gain_replacements :
    let source : Ref := ⟨2,0⟩
    let s : State Text := {cards := [gainRule 2, gainRule 3, observer]}
    let next := changeLifeOn book s.board s source .one 2
    let blocked := {s with cards := forbid .gain :: s.cards}
    let erased := {s with cards := gainRule 0 :: s.cards}
    next.life.one = 32 ∧ events next = [.gainedLife .one 12 source] ∧
    changeLifeOn book s.board s source .one 0 = s ∧
    changeLifeOn book blocked.board blocked source .one 2 = blocked ∧
    changeLifeOn book erased.board erased source .one 2 = erased ∧
    (changeLifeOn book s.board s source .two 2).life.two = 22 := by decide +kernel

theorem payment_is_loss :
    let s : State Text := {cards := [observer], life := ⟨3,20⟩}
    (payLife? book s .one 3).map (fun t => (t.life.one,events t)) = some (0,[.lostLife .one 3 .payment]) ∧
    payLife? book s .one 4 = none ∧
    payLife? book {s with cards := forbid .lose :: s.cards} .one 1 = none := by decide +kernel

private def resolve (ops : List (Instruction [])) (cards : List (Card Text) := [])
    (life : PerPlayer Int := .both 20) : Option (State Text) := do
  let face : Face Text := {name := "Life witness", types := [.sorcery], abilities := [.text (.spell {instructions := ops})]}
  let spell : Card Text := {printed := face, owner := .one, place := .stack .one []}
  let s : State Text := {cards := spell :: cards, life}
  let next ← play? book s (.act .one .pass)
  play? book next (.act .two .pass)

theorem set_total :
    (resolve [.setLife .eachPlayer 7] [observer, gainRule 2] ⟨4,12⟩).any (fun s =>
      s.life == ⟨10,7⟩ && events s == [.gainedLife .one 6 ⟨0,0⟩, .lostLife .two 5 (.effect ⟨0,0⟩)]) := by decide +kernel

theorem life_gain_cost :
    let offer : Instruction [] := .ifPaysCost .controller .mandatory (.gainLife .controller 2)
      (.changeLife (.opponentsOf .controller) (-3)) .nothing
    (resolve [offer] [gainRule 2]).any (fun s => s.life == ⟨24,17⟩) ∧
    (resolve [offer] [gainRule 2, forbid .gain]).any (fun s => s.life == .both 20) := by decide +kernel

theorem redistribute_choice : (do
    let op : Instruction [] := .redistributeLife .controller .eachPlayer
    let s ← resolve [op, .changeLife .controller 1] [] ⟨5,12⟩
    guard (Play.decision s == .chooseLifeTotals .one [.one,.two])
    let swap := [(.one,12),(.two,5)]
    guard ((play? book s (.chooseLifeTotals .two swap)).isNone &&
      (play? book s (.chooseLifeTotals .one [(.one,5),(.two,13)])).isNone &&
      (play? book s (.chooseLifeTotals .one [(.one,5),(.one,12)])).isNone)
    let t ← play? book s (.chooseLifeTotals .one swap)
    guard (t.life == ⟨13,5⟩ && t.resolutionPrompt.isNone)
    let blocked ← resolve [op] [forbid .gain] ⟨5,12⟩
    guard ((play? book blocked (.chooseLifeTotals .one swap)).isNone &&
      (play? book blocked (.chooseLifeTotals .one [(.two,12),(.one,5)])).isSome)
    let floor ← resolve [op] [forbid .lose] ⟨12,5⟩
    guard ((play? book floor (.chooseLifeTotals .one [(.one,5),(.two,12)])).isNone)
    return true) = some true := by decide +kernel

theorem nonpositive_loss_pending [DecidableEq α] (s : State α) (board : Board α) (book : Rulebook α)
    (p : Player) (h : s.life p ≤ 0) (permitted : board.permitsGameResult book .lose p = true) :
    StateBasedAction.lose p ∈ pendingOn s board book := by
  unfold pendingOn
  apply mem_replaceDestructions_of_independent (independent := rfl)
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_filterMap.mpr
  exact ⟨p, by cases p <;> simp, by simp [State.lossAtCheck, h, permitted]⟩

theorem signed_life_amounts (n : Int) :
    LifeAdjustment.set.delta n (2*n) = n ∧
    LifeAdjustment.gain.delta n (-2) = 0 ∧ LifeAdjustment.lose.delta n (-2) = 0 := by
  simp [LifeAdjustment.delta]
  omega

theorem simultaneous_damage :
    let attacker := permanent [.keyword .lifelink]
    let s : State Text := {cards := [attacker,attacker,observer]}
    let hit (slot n : Nat) : DamageEvent Text := ⟨⟨slot,0⟩,s.board.lookup ⟨slot,0⟩,.player .two,n,true⟩
    let t := dealDamage book s [hit 0 2,hit 1 1]
    t.life = ⟨23,17⟩ ∧ events t = [.gainedLife .one 2 ⟨0,0⟩,.gainedLife .one 1 ⟨1,0⟩,
      .lostLife .two 3 (.damage [(⟨0,0⟩,2),(⟨1,0⟩,1)])] := by decide +kernel

end Qedh.Tests.Life
