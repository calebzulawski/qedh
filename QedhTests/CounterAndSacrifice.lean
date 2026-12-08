import QedhTests.XMage.Snapshot

namespace Qedh.Tests.CounterAndSacrifice
open Cards

private def r (slot : Nat) (generation := 0) : Ref := ⟨slot,generation⟩
private def card (face : Face Text) (place : Place) (owner := Player.one) : Card Text :=
  {printed := face, owner, place}
private def instant (body : AbilityBody) : Face Text :=
  {name := "Spell", types := [.instant], cost := some {}, abilities := [.text (.spell body)]}
private def artifact (abilities : List (Ability Text)) : Face Text :=
  {name := "Artifact", types := [.artifact], abilities}
private def creature : Face Text := {name := "Creature", types := [.creature], stats := some ⟨1,1⟩}
private def passes (p : Player := .one) := [Move.act p .pass, .act p.opponent .pass]

/-- CR 603.10e. Only the ability on the pre-counter stack spell can observe
this event. The spell remembers its controller and targets after it has gone
to its owner's library. The countering spell has a separate stack identity. -/
private def afterCounter : Option (State Text) := do
  let watching := Trigger.spellCountered (.both (.controlledBy .controller) (.targetCount 1))
    (some (.both (.controlledBy .opponents) (.spell (.hasColor .blue))))
  let observe : AbilityBody := {instructions := [.adjustLife (.one .triggeringPlayer) .gain
    (.objectQuantity .eventSubject .manaValue)]}
  let body := AbilityBody.withTarget .player fun t => [.changeLife (.target t) (-5)]
  let target := {instant body with cost := some {generic := 4}, abilities :=
    [.text (.spell body), .text (.scoped (.only [.stack]) (.triggered watching observe)),
     .text (.scoped (.only [.graveyard,.library]) (.triggered watching observe))]}
  let counter := {instant (AbilityBody.withTarget (.stackObject (.spell .any)) fun t =>
    [.counterStackObject t .ownersLibrary]) with colors := [.blue]}
  let s : State Text := {cards := [{card target (.stack .two [.player .one]) with position := 1},
    card counter (.stack .one [.object (r 0)]), card creature .library]}
  replay book s (passes .one)

theorem counter_uses_pre_event_abilities : (do
    let s ← afterCounter
    let [a] := s.waiting | none
    let .trigger _ (.spellCountered fact) _ := a.origin | none
    let remembered ← a.lastKnown.lookup (r 0)
    guard (a.controller == .two && a.source == r 0 && s.library .one == [r 0 1,r 2] &&
      a.origin.publicArrival?.isNone && fact.spell == r 0 && fact.controller == .two &&
      fact.destination == .library .one && fact.targets == [.player .one] &&
      fact.cause == some ⟨.spell (r 1), .one, [.object (r 0)]⟩ && remembered.zone == .stack)
    let done ← replay book s (.stackTriggers .two [.plain a.id] :: passes .one)
    return done.life == ⟨20,24⟩ && done.stack.isEmpty && done.waiting.isEmpty) = some true := by decide +kernel

#guard (do
    let s ← afterCounter
    let loaded ← (XMage.roundTripState s).toOption
    return loaded == s) == some true

/-- CR 701.6b. Countering an ability does not reverse the mana, life, tap or
sacrifice that paid for its activation. It produces no spell-counter trigger. -/
theorem paid_activation_stays_paid : (do
    let price : ActivationCost := {zoneCosts := [.source .sacrifice], mana := {generic := 1}, life := 2}
    let source := artifact [.text (.activated price {instructions := [.changeLife .controller 10]})]
    let stop := instant (AbilityBody.withTarget (.stackObject .activated) fun t => [.counterStackObject t])
    let watcher := artifact [.text (.triggered (.spellCountered .any) {})]
    let s : State Text := {cards := [card source (.battlefield .one), card forest (.battlefield .one),
      card stop .hand .two, card watcher (.battlefield .one)]}
    let paying ← play? book s (.act .one (.activate (r 0) 0 [])
      {taps := [(r 1,.colored .green)], spent := [.colored .green]})
    let done ← replay book paying ([.act .one .pass, .act .two (.cast (r 2) [.ability 0])] ++ passes .two)
    let land ← done.board.lookup (r 1)
    let oldSource ← done.board.lookup (r 0 1)
    return done.stack.isEmpty && done.waiting.isEmpty && land.card.tapped && oldSource.zone == .graveyard .one &&
      done.mana.one.isEmpty && done.life == ⟨18,20⟩) = some true := by decide +kernel

private def massSacrifice : Option (State Text) := do
  let spell := instant {instructions := [.sacrifice (.permanents (.hasType .creature)) (.specified .two),
    .givePlayerCounters .controller .energy 1]}
  let self := {creature with abilities := [.text (.triggered (.sacrifices .controller) {}),
    .text (.triggered .selfDies {})]}
  let underTwo := fun owner => card creature (.battlefield .two) owner
  let s : State Text := {cards := [card spell (.stack .one), underTwo .two, underTwo .two,
    underTwo .one, underTwo .one, {card self (.battlefield .two) with counters := [.finality,.shield]},
    card creature (.battlefield .one)]}
  replay book s (passes .one)

/-- CR 101.4, 404.3, 603.10a, 701.21a. Two owners order their own cards
before any move. A permanent that will be exiled observes the whole batch
including its own sacrifice, and its death trigger never occurs. -/
theorem owners_order_one_sacrifice_event : (do
    let first ← massSacrifice
    guard (first.graveyardChoice.any (fun q => q.owner == .one && q.cards == [r 3,r 4]) &&
      first.waiting.isEmpty && first.playerCounters.one.isEmpty)
    guard ((play? book first (.orderGraveyard .two [r 2,r 1])).isNone &&
      (play? book first (.orderGraveyard .one [r 4,r 4])).isNone)
    let second ← play? book first (.orderGraveyard .one [r 4,r 3])
    guard (second.graveyardChoice.any (fun q => q.owner == .two && q.cards == [r 1,r 2]) &&
      second.waiting.isEmpty && (second.board.inZone .battlefield).length == 6)
    let done ← play? book second (.orderGraveyard .two [r 1,r 2])
    let facts := done.waiting.filterMap fun a => match a.origin with
      | .trigger _ (.sacrificed p old dest _) _ => some (p,old,dest)
      | _ => none
    return done.waiting.length == 5 && done.waiting.all (fun a => a.source == r 5 && a.controller == .two) &&
      facts.contains (.two,r 5,.exile) && (done.board.inZone (.graveyard .one)).map Object.ref == [r 0 1,r 4 1,r 3 1] &&
      (done.board.inZone (.graveyard .two)).map Object.ref == [r 1 1,r 2 1] &&
      (done.board.inZone .battlefield).map Object.ref == [r 6] && done.playerCounters.one == [.energy]) =
    some true := by decide +kernel

#guard (do
    let s ← massSacrifice
    let middle ← play? book s (.orderGraveyard .one [r 4,r 3])
    let loaded ← (XMage.roundTripState middle).toOption
    let restored ← play? book loaded (.orderGraveyard .two [r 1,r 2])
    let original ← play? book middle (.orderGraveyard .two [r 1,r 2])
    return loaded == middle && restored == original) == some true

/-- A sacrifice to exile and a death by destruction remain distinct. When a
sacrifice is also a death, an increase based on either cause sees the same fact. -/
theorem related_causes :
    let sacrifice := Trigger.sacrifices .everyone
    let death := Trigger.dies (.hasType .creature)
    let observer := artifact [.text (.triggered death {}), .text (.triggered sacrifice {}),
      .text (.staticRules {additionalTriggers := [{cause := some sacrifice},{cause := some death}]})]
    let start : State Text := {cards := [card observer (.battlefield .one), card creature (.battlefield .two) .two]}
    let offered := sacrificePermanents book start .two [r 1,r 1,r 0]
    let exiled := sacrificePermanents book (start.edit (r 1) fun c => {c with counters := [.finality]}) .two [r 1]
    let destroyed := destroyPermanent book start (r 1)
    offered.waiting.length = 6 ∧ exiled.waiting.length = 2 ∧ destroyed.waiting.length = 2 := by decide +kernel

end Qedh.Tests.CounterAndSacrifice
