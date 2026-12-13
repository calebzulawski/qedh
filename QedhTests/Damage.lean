import Qedh.Play
import Qedh.Cards

namespace Qedh.Tests.Damage
open Cards

private def r (n : Nat) : Ref := ⟨n,0⟩
private def card (face : Face Text) (p := Player.one) : Card Text :=
  {printed := face, owner := p, place := .battlefield p}
private def bear (abilities : List (Ability Text) := []) :=
  card {grizzlyBears with abilities}
private def hit (s : State Text) (source : Nat) (target : Target) (n : Nat) (combat := false) : DamageEvent Text :=
  ⟨r source,s.board.lookup (r source),target,n,combat⟩
private def receipt (source : Nat) (dst : Target) (n : Nat) (combat := false) : DamageReceipt :=
  ⟨⟨r source,dst,n⟩,combat,some .one⟩
private def captured (s : State Text) := s.waiting.filterMap fun a => match a.origin with
  | .trigger _ event _ => some event | _ => none

/-- When both players take damage simultaneously, an Aura watching damage
to its enchanted player captures just that player's part of the event. -/
theorem damage_to_enchanted_player :
    let condition := Trigger.attachedPlayerEvent (.damage {} .byRecipient)
    let aura : Face Text :=
      {name := "Aura", types := [.enchantment],
       subtypes := [.classified .enchantment "Aura"], abilities := [.enchant (.player .everyone), .text (.triggered condition {})]}
    let s : State Text := {cards := [{card aura with attachment := some ⟨.player .two,false⟩},bear]}
    captured (dealDamage book s [hit s 1 (.player .one) 1,hit s 1 (.player .two) 2]) =
      [.damageDealt [receipt 1 (.player .two) 2]] := by decide +kernel

theorem positive_dealt [DecidableEq α] (book : Rulebook α) (s : State α) (events : List (DamageEvent α))
    (e : DamageEvent α) (h : e ∈ (prepareDamage book s events).dealt) :
    0 < e.amount := of_decide_eq_true (List.all_eq_true.mp (prepareDamage book s events).positive e h)

theorem zero_damage [DecidableEq α] (book : Rulebook α) (s : State α) (e : DamageEvent α) :
    dealDamage book s [{e with amount := 0}] = s := dealDamage_zero book s e

/-- CR 614.7a. A zero assignment anywhere in a simultaneous batch cannot
supply a damage event to a replacement or change any other assignment. -/
theorem ignore_zero_assignment [DecidableEq α] (book : Rulebook α) (s : State α)
    (before after : List (DamageEvent α)) (e : DamageEvent α) :
    prepareDamage book s (before ++ {e with amount := 0} :: after) =
      prepareDamage book s (before ++ after) := prepareDamage_erase_zero book s before after e

theorem legal_recipients :
    let s : State Text := {cards := [card forest, bear, {bear with place := .hand},
      card {grizzlyBears with types := [.battle]}, card {grizzlyBears with types := [.planeswalker]}]}
    let targets := [Target.player .two,.object (r 0),.object (r 1),.object (r 2),.object (r 3),
      .object (r 4),.ability 9,.object ⟨1,1⟩]
    (targets.map (Target.canReceiveDamage s.board)) = [true,false,true,false,true,true,false,false] ∧
    ((prepareDamage book s (targets.map (hit s 0 · 1))).dealt.map DamageEvent.target) =
      [.player .two,.object (r 1),.object (r 3),.object (r 4)] := by decide

private def threeTypes :=
  {bear with
    printed := {grizzlyBears with types := [.creature,.planeswalker,.battle], stats := some ⟨4,8⟩},
    counters := List.replicate 3 CounterKind.loyalty ++ List.replicate 5 CounterKind.defense}

theorem concurrent_results :
    let s : State Text := {cards := [bear [.keyword .wither,.keyword .infect,.keyword .lifelink,
      .keyword (.toxic 2),.keyword (.toxic 1)],threeTypes]}
    let events := [hit s 0 (.object (r 1)) 4 true,hit s 0 (.player .two) 2 true]
    let t := dealDamage book s events
    let results := (prepareDamage book s events).results
    t.life = ⟨26,20⟩ ∧ (t.playerCounters .two).count .poison = 5 ∧
      results.contains (.putMinusCounters (r 0) (some .one) (r 1) 4) ∧
      results.contains (.givePoison (r 0) (some .one) .two 5) ∧
      (t.cards[1]?).any (fun c => c.damage == 0 && c.counters.count .minusOne == 4 &&
        c.counters.count .loyalty == 0 && c.counters.count .defense == 1) := by decide

private def damageSpell (body : AbilityBody) : Face Text :=
  {name := "Damage witness", types := [.instant], cost := some {}, abilities := [.text (.spell body)]}

theorem other_object_deals_damage : (do
    let body := AbilityBody.withTargets [creatureSlot,.anyDamageTarget] fun dealer target =>
      [.dealDamage ⟨.object dealer,.target target,.powerOf (.object dealer)⟩]
    let spell : Card Text := {printed := damageSpell body,owner := .two,place := .stack .two [.object (r 1),.player .two]}
    let s : State Text := {cards := [spell,bear [.keyword .lifelink,
      .text (.triggered (.damage {dealer := .thisObject} .byPair) {})]]}
    let next ← play? book s (.act .one .pass)
    let t ← play? book next (.act .two .pass)
    return (t.life,captured t)) = some (⟨22,18⟩,[.damageDealt [receipt 1 (.player .two) 2]]) := by decide

private def fightPosition (second : Ref) : State Text :=
  let body := AbilityBody.withTargets [creatureSlot, creatureSlot] fun first second =>
    [.fight (.object first) (.object second), .changeLife .controller 1]
  let spell : Card Text :=
    {printed := damageSpell body, owner := .one, place := .stack .one [.object (r 1), .object second]}
  let fighter := card {grizzlyBears with stats := some ⟨2, 6⟩, abilities :=
    [.keyword .lifelink, .text (.triggered (.damage {} .together) {})]}
  let rival := card {grizzlyBears with stats := some ⟨3, 6⟩} .two
  {cards := [spell, fighter, rival]}

/-- CR 701.14a,d. Both creatures supply damage in the same noncombat event,
with the correct sources for abilities such as lifelink. -/
theorem fight_simultaneous : (do
    let t ← replay book (fightPosition (r 2)) [.act .one .pass, .act .two .pass]
    return (t.cards.map Card.damage, t.life.one, captured t)) =
      some ([0, 3, 2], 23, [.damageDealt [receipt 1 (.object (r 2)) 2,
        ⟨⟨r 2, .object (r 1), 3⟩, false, some .two⟩]]) := by decide

/-- CR 701.14b,c. Self-fighting has one doubled hit. Losing just one target
skips both hits while the spell still follows its remaining instructions. -/
theorem fight_self_and_illegal : (do
    let pass : List Move := [.act .one .pass, .act .two .pass]
    let self ← replay book (fightPosition (r 1)) pass
    let pair := fightPosition (r 2)
    let shrouded := pair.edit (r 2) fun c => {c with printed.abilities := [.keyword .shroud]}
    let illegal ← replay book shrouded pass
    let departed := pair.moveToTop (r 2) .graveyard
    let gone ← replay book departed pass
    let nonCreature := pair.edit (r 2) fun c => {c with printed.types := [.artifact]}
    return captured self == [.damageDealt [receipt 1 (.object (r 1)) 4]] && self.life.one == 25 &&
      illegal.life.one == 21 && gone.life.one == 21 &&
      illegal.cards.map Card.damage == [0, 0, 0] && gone.cards.map Card.damage == [0, 0, 0] &&
      (fightEvents nonCreature.board (r 1) (r 2)).isEmpty) = some true := by decide

theorem overflow_before_replacement :
    let twice := bear [.text (.staticRules {damageMultipliers := [⟨.any,2,.any⟩]})]
    let s : State Text := {cards := [twice, {bear with damage := 1}, bear]}
    let overflow := redirectExcess s.board (hit s 0 (.object (r 1)) 4) [] (.player .two)
    let t := dealDamage book s overflow
    overflow.map DamageEvent.amount = [1,3] ∧ t.life.two = 14 ∧ (t.cards[1]?).any (·.damage == 3) ∧
    (redirectExcess s.board (hit s 0 (.object (r 1)) 4) [hit s 2 (.object (r 1)) 1] (.player .two)).map
      DamageEvent.amount = [0,4,1] := by decide

theorem simultaneous_toxic :
    let s : State Text := {cards := [bear [.keyword (.toxic 2)]]}
    let hitPlayer := hit s 0 (.player .two) 1 true
    let t := dealDamage book s [hitPlayer,hitPlayer]
    (t.playerCounters .two).count .poison = 2 ∧ t.life.two = 18 := by decide

/-- CR 702.164a–c. Duplicate toxic values add, with no effect on the amount
of ordinary life loss. Noncombat assignments and noncreature sources add no poison. -/
theorem toxic_total_and_combat :
    let keys : List (Ability Text) := [.keyword (.toxic 2),.keyword (.toxic 2),.keyword .lifelink]
    let creature := bear keys
    let artifact := {creature with printed.types := [.artifact]}
    let s : State Text := {cards := [creature,artifact]}
    let dealt := dealDamage book s [hit s 0 (.player .two) 1 true,hit s 1 (.player .two) 1 true,
      hit s 0 (.player .two) 1]
    (keys[0]?).any (fun a => a.category book == .staticAbility) ∧
      creature.printed.totalToxicValue = 4 ∧ (dealt.playerCounters .two).count .poison = 4 ∧
      dealt.life = ⟨23,17⟩ := by decide +kernel

theorem excess_multiple_types :
    let watch := bear [.text (.triggered (.excessDamage .any) {})]
    let s : State Text := {cards := [watch,threeTypes,bear]}
    let x := hit s 0 (.object (r 1)) 2
    let y := hit s 2 (.object (r 1)) 4
    captured (dealDamage book s [x,y]) = [.excessDamageDealt (r 1) 3 [x.receipt,y.receipt]] ∧
    captured (dealDamage book s [x]) = [] ∧
    let deadly := {s with cards := [watch,threeTypes,bear [.keyword .deathtouch]]}
    let z := hit deadly 2 (.object (r 1)) 4
    captured (dealDamage book deadly [x,z]) = [.excessDamageDealt (r 1) 5 [x.receipt,z.receipt]] := by decide

theorem filtered_triggers :
    let watch := bear [.text (.triggered (.damage {dealer := .matching (.hasKeyword .lifelink)} .bySource) {}),
      .text (.triggered (.damage {recipient := .permanent .thisObject} .byRecipient) {})]
    let s : State Text := {cards := [bear [.keyword .lifelink],watch,bear]}
    let a := hit s 0 (.object (r 1)) 1
    let b := hit s 0 (.player .two) 2
    let c := hit s 2 (.object (r 1)) 3
    captured (dealDamage book s [a,b,c]) = [.damageDealt [a.receipt,b.receipt],.damageDealt [a.receipt,c.receipt]] := by decide

theorem resolve_captured_damage : (do
    let strike := AbilityBody.withTarget .player fun p =>
      [.dealDamage ⟨.source,.target p.asDamage,.eventAmount⟩]
    let reflect := bear [.keyword .lifelink,
      .text (.triggered (.damage {recipient := .permanent .thisObject} .byRecipient) strike)]
    let s : State Text := {cards := [reflect,bear,bear]}
    let t := dealDamage book s [hit s 1 (.object (r 0)) 2,hit s 2 (.object (r 0)) 1]
    let t ← play? book t (.stateBased [])
    let t ← play? book t (.stackTriggers .one [.plain 0 [.player .two]])
    let t ← play? book t (.act .one .pass)
    let t ← play? book t (.act .two .pass)
    return (t.life,(t.cards[0]?).map Card.place)) = some (⟨23,17⟩,some .graveyard) := by decide

theorem prevention_and_prohibition :
    let prevention : DamageRule := ⟨.prevent,{combat := some true}⟩
    let s : State Text := {cards := [bear [.text (.staticRules {damageRules := [prevention]})],bear]}
    let burn := hit s 1 (.player .two) 3
    let swing := {burn with combat := true}
    let exception : ActiveDamageRule := {
      origin := r 3, controller := .two, rule := ⟨.cannotPrevent,{}⟩,
      duration := .untilEndOfTurn, chosen := some (.object (r 1))}
    dealDamage book s [swing] = s ∧ (dealDamage book s [burn]).life.two = 17 ∧
    (dealDamage book {s with damageRules := [exception]} [swing]).life.two = 17 ∧
    (finishCleanup {s with damageRules := [exception]}).damageRules = [] := by decide

/-- The CR 120.5 example, observed on both sides of the SBA checkpoint. -/
theorem bolt_and_state_based_destruction : (do
    let bolt := damageSpell (AbilityBody.withTarget .anyDamageTarget fun who => [.damageTarget who 3])
    let s : State Text := {cards := [{printed := bolt,owner := .one,place := .stack .one [.object (r 1)]},bear]}
    let first ← play? book s (.act .one .pass)
    let dealt ← play? book first (.act .two .pass)
    guard ((dealt.board.lookup (r 1)).any (fun o => o.zone == .battlefield && o.card.damage == 3) &&
      pending dealt == [.die (r 1) .lethalDamage] && (play? book dealt (.act .one .pass)).isNone)
    let settled ← play? book dealt (.stateBased [])
    return (settled.board.lookup ⟨1,1⟩).map Object.zone) = some (some (.graveyard .one)) := by decide

theorem deathtouch_checkpoint :
    let src := bear [.keyword .deathtouch,.keyword .deathtouch]
    let s : State Text := {cards := [src,bear,bear [.keyword .indestructible]]}
    let t := dealDamage book s [hit s 0 (.object (r 1)) 1,hit s 0 (.object (r 2)) 1]
    pending t = [.die (r 1) .deathtouch] ∧ (stateBasedRound t []).any (fun next =>
      next.deathtouchDamage.isEmpty && (next.cards[2]?).any (·.damage == 1)) ∧
    let durable := dealDamage book s [hit s 0 (.object (r 2)) 1]
    (play? book durable (.act .one .pass)).any (fun next => next.deathtouchDamage.isEmpty && (next.cards[2]?).any (·.damage == 1)) ∧
    let moved := s.moveToTop (r 0) .graveyard
    pending (dealDamage book moved [hit s 0 (.object (r 1)) 1]) = [.die (r 1) .deathtouch] := by decide

theorem trample_assignment :
    let s : State Text := {
      cards := [bear [.keyword .trample,.keyword .deathtouch], card grizzlyBears .two],
      step := .damage, window := .turnAction, attackers := [r 0], blocks := [⟨r 1,r 0⟩]}
    let split := [Hit.mk (r 0) (.object (r 1)) 1,Hit.mk (r 0) (.player .two) 1]
    DamageOK s s.board split ∧ ¬ DamageOK s s.board [⟨r 0,.player .two,2⟩] ∧
      (play? book s (.act .one (.damage split))).any (fun t => t.life.two == 19 &&
        (pending t).contains (.die (r 1) .deathtouch)) := by decide

theorem marked_damage_persists :
    let s : State Text := {cards := [bear,card {grizzlyBears with types := [.artifact]}]}
    let chipped := dealDamage book s [hit s 1 (.object (r 0)) 1]
    let changed := chipped.edit (r 0) (fun c => {c with printed.types := [.artifact]})
    (changed.cards[0]?).any (·.damage == 1) ∧ pending changed = [] ∧
      ((finishCleanup changed).cards[0]?).any (·.damage == 0) := by decide

theorem wither_and_infect :
    let s : State Text := {cards := [bear [.keyword .wither],bear [.keyword .infect],bear]}
    let parts slot := [hit s slot (.object (r 2)) 2,hit s slot (.player .two) 1]
    let w := dealDamage book s (parts 0)
    let i := dealDamage book s (parts 1)
    (w.cards[2]?).any (fun c => c.damage == 0 && c.counters.count .minusOne == 2) ∧
      (i.cards[2]?).any (fun c => c.damage == 0 && c.counters.count .minusOne == 2) ∧
      w.life.two = 19 ∧ i.life.two = 20 ∧ (w.playerCounters .two).isEmpty ∧
      (i.playerCounters .two).count .poison = 1 := by decide

theorem damage_keywords_follow_live_sources_in_every_zone :
    let keys := [.keyword .lifelink, .keyword .wither, .keyword .infect]
    let source := bear (keys ++ keys)
    let places : List Place := [.hand, .library, .graveyard, .exile, .command, .stack .one, .battlefield .one]
    keys.all (fun ability => ability.category book == .staticAbility) && places.all (fun place =>
      let s : State Text := {cards := [{source with place}, bear]}
      let controller := (s.board.lookup (r 0)).bind (·.values.controller)
      let batch := prepareDamage book s [hit s 0 (.player .two) 1, hit s 0 (.object (r 1)) 1]
      batch.results == [.gain (r 0) .one 2, .givePoison (r 0) controller .two 1,
        .putMinusCounters (r 0) controller (r 1) 1]) := by decide

set_option maxRecDepth 4500 in
theorem damage_keywords_use_last_battlefield_characteristics : (do
    let body := AbilityBody.withTarget .anyDamageTarget fun target => [
      .dealDamage ⟨.source, .player (.specified .two), .constant 1⟩
        [⟨.source, .target target, .constant 1⟩]]
    let fire := Ability.text (.activated {zoneCosts := [.source .sacrifice]} body)
    let plain := bear [fire]
    let states := fun (keywords : List (Ability Text)) =>
      ({
        cards := [plain, bear]
        effects := [{
          layer := .ability
          timestamp := 1
          selector := .ref (r 0)
          change := .grantAbilities keywords}]} : State Text)
    let act := Move.act .one (.activate (r 0) 0 [.object (r 1)])
    let resolve := fun st => replay book st [act, .act .one .pass, .act .two .pass]
    let wither ← resolve (states [.keyword .wither, .keyword .wither, .keyword .lifelink])
    let infect ← resolve (states [.keyword .infect, .keyword .infect])
    return wither.life == ⟨22, 19⟩ && infect.life == ⟨20, 20⟩ &&
      (infect.playerCounters .two).count .poison == 1 &&
      [wither, infect].all (fun result => result.cards[1]?.any fun c =>
        c.damage == 0 && c.counters.count .minusOne == 1)) = some true := by decide

theorem permanent_spell_source : (do
    let rule : ActiveDamageRule := {
      origin := r 1, controller := .two, rule := ⟨.prevent,{}⟩, duration := .untilEndOfTurn, chosen := some (.object (r 0))}
    let s : State Text := {cards := [{bear with place := .stack .one []}], damageRules := [rule]}
    let t ← enterBattlefield? book s (r 0) .one
    let permanent := Ref.mk 0 1
    let gone := t.moveToTop permanent .graveyard
    guard (gone.damageSourceChoices.contains (.object (r 0)) && gone.damageSourceChoices.contains (.object permanent) &&
      !gone.damageSourceChoices.contains (.object ⟨0,2⟩))
    let packets : List (DamageEvent Text) := [⟨r 0,s.board.lookup (r 0),.player .two,2,false⟩,
      ⟨permanent,t.board.lookup permanent,.player .two,3,false⟩]
    return (dealDamage book t packets).life.two) = some 20 := by decide

theorem chosen_source : (do
    let shield := damageSpell {instructions := [.chooseDamageSource .controller ⟨.prevent,{}⟩ .untilEndOfTurn]}
    let s : State Text := {cards := [{printed := shield,owner := .one,place := .stack .one []},
      card forest, {bear with place := .hand}, {bear with place := .command}]}
    let first ← play? book s (.act .one .pass)
    let prompt ← play? book first (.act .two .pass)
    guard (prompt.damageSourceChoices.contains (.object (r 1)) && prompt.damageSourceChoices.contains (.object (r 3)) &&
      (play? book prompt (.chooseDamageSource .one (.object (r 2)))).isNone &&
      (play? book prompt (.chooseDamageSource .two (.object (r 1)))).isNone)
    let next ← play? book prompt (.chooseDamageSource .one (.object (r 1)))
    return (dealDamage book next [hit next 1 (.player .two) 2,hit next 3 (.player .two) 1]).life.two) = some 19 := by decide

end Qedh.Tests.Damage
