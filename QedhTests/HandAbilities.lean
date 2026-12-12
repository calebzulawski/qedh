import QedhTests.XMage.Snapshot

namespace Qedh.Tests.HandAbilities
open Cards

private def r (slot : Nat) : Ref := ⟨slot,0⟩
private def card (face : Face Text) (place : Place) (owner := Player.one) : Card Text :=
  {printed := face, place, owner}
private def enchantment (abilities : List AbilityText) : Card Text :=
  card {name := "Observer", types := [.enchantment], abilities := abilities.map (fun text => .text text)}
    (.battlefield .one)
private def passes : List Move := [.act .one .pass, .act .two .pass]
private def activate (source : Nat) (targets : List Target := []) : Move :=
  .act .one (.activate (r source) 0 targets)

/-- Reveal triggers and the activation have distinct identities. Both cycle
and discard descriptions match the same payment even if the card goes to exile. -/
theorem cycling_event_and_replacement : (do
    let cycleOrDiscard := Trigger.either (.cycles .controller) (.discards .controller)
    let cycler := {grizzlyBears with abilities := [
      .cycling {}, .text (.whenCycled {instructions := [.changeLife .controller 2]})]}
    let exile : Face Text := {name := "Replacement", types := [.enchantment], abilities := [
      .exileInsteadOfGraveyard {fromZone := some .hand}]}
    let s : State Text := {turn := 4, cards := [
      card cycler .hand,
      enchantment [.triggered (.reveals .controller .hasCycling) {}, .triggered cycleOrDiscard {}],
      card exile (.battlefield .one), card forest .library]}
    let ordinary := s.discardCard (r 0) book
    let paid ← play? book s (activate 0)
    let [stacked] := paid.stackAbilities | none
    let event := GameEvent.cardsDiscarded .one [⟨r 0,.one,.exile⟩] (.cycling 1)
    let [revealed,self,combined] := paid.waiting | none
    guard (stacked.ability.id == 1 && [revealed.id,self.id,combined.id] == [0,2,3] &&
      (revealed.lastKnown.lookup (r 0)).any (·.zone == .hand .one) &&
      self.source == (r 0).next && self.origin == .trigger .selfCycles event &&
      combined.origin == .trigger cycleOrDiscard event &&
      ordinary.waiting.map AbilityInstance.origin ==
        [.trigger cycleOrDiscard (.cardsDiscarded .one [⟨r 0,.one,.exile⟩])] &&
      paid.cards[0]?.any (fun c => c.place == .exile && c.discardedOn == some 4))
    let pushed ← play? book paid (.stackTriggers .one (paid.waiting.map fun a => .plain a.id []))
    let next ← replay book pushed (passes ++ passes ++ passes ++ passes)
    return next.drawsThisTurn.one == 1 && next.life.one == 22 &&
      (next.board.lookup (r 3).next).any (·.zone == .hand .one)) = some true := by decide +kernel

/-- Basic landcycling shares cycling's cost modifiers and restrictions.
The found card is revealed before it moves, then the remaining library is shuffled. -/
theorem typecycling_search_and_cost : (do
    let basic := ObjectFilter.both (.hasType .land) (.hasSupertype .basic)
    let cycler := {grizzlyBears with abilities := [.cycling {mana.generic := 1} (some basic)]}
    let discount := enchantment [.staticRules {costRules := [
      {change := .reduce (.single (.generic 1)), subject := .cyclingAbility}]}]
    let observer := enchantment [.triggered (.reveals .controller (.hasType .land)) {}]
    let s : State Text := {cards := [card cycler .hand, discount, observer, card forest .library,
      {card alphaMyr .library with position := 1}, {card grizzlyBears .library with position := 2}]}
    let action := Action.activate (r 0) 0 []
    let blocked := {s with cards := s.cards ++
      [enchantment [.staticRules {prohibitions := [.cycleCards .everyone]}]]}
    guard (isLegal book s .one action && !isLegal book blocked .one action)
    let cycling ← play? book s (activate 0)
    let searching ← replay book cycling passes
    let options ← searching.searchOptionsFor? .one
    guard (options.candidates == [r 3] && options.minimum == 0 &&
      (play? book searching (.findCards .one [r 4])).isNone)
    let found ← play? book searching (.findCards .one [r 3])
    let done ← play? book found (.shuffleOutcome [r 5,r 4])
    return done.library .one == [r 5,r 4] &&
      (done.board.lookup (r 3).next).any (·.zone == .hand .one) &&
      done.waiting.map AbilityInstance.origin ==
        [.trigger (.reveals .controller (.hasType .land)) (.revealed .one (r 3))]) =
    some true := by decide +kernel

theorem hand_abilities_exist_outside_hand : (do
    let cycling : Ability Text := .cycling {} (some (.hasType .land))
    let abilities := [cycling, .text (.transmute {}), .text (.reinforce 2 {})]
    let s : State Text := {cards := [card {alphaMyr with abilities} (.battlefield .one)]}
    let o ← s.board.lookup (r 0)
    return ObjectFilter.hasCycling.matches s.board o && o.values.face.abilities.all (fun a =>
      a.category book == .activated && (o.activationModes book a).isEmpty)) = some true := by decide

/-- The physical hand card remains revealed through the stack activation. -/
theorem hidden_activation_reveal_duration : (do
    let body := AbilityText.scoped (.only [.hand]) (.activated {} {})
    let s : State Text := {cards := [card {grizzlyBears with abilities := [.text body]} .hand]}
    let next ← play? book s (activate 0)
    let original ← next.stackAbilities.head?
    let copied := next.putAbilityCopy original.ability .one []
    let countered := counterStackObject book copied (.ability original.ability.id)
    let finished ← replay book next passes
    return next.revealedByActivations == [r 0] && finished.revealedByActivations.isEmpty &&
      countered.stackAbilities.length == 1 && countered.revealedByActivations.isEmpty &&
      finished.cards == s.cards) = some true := by decide +kernel

/-- Transmute reads the discard's public successor. If it leaves the
graveyard before resolution, the search uses that incarnation's last known value. -/
theorem transmute_mana_value : (do
    let source := {grizzlyBears with abilities := [.text (.transmute {})], cost := some {generic := 4}}
    let changed := {source with cost := some {generic := 2}}
    let s : State Text := {
      cards := [card source .hand, card grizzlyBears .library,
        {card {alphaMyr with cost := some {generic := 4}} .library with position := 1},
        {card forest .library with position := 2}]
      effects := [{layer := .copy, timestamp := 1, selector := .ref (r 0), change := .copyFace changed}]}
    guard (!isLegal book {s with step := .upkeep} .one (.activate (r 0) 0 []))
    let next ← play? book s (activate 0)
    guard ((next.board.lookup (r 0).next).any (·.manaValue == 4))
    let searching ← replay book (next.moveToTop (r 0).next .exile) passes
    let options ← searching.searchOptionsFor? .one
    guard (options.candidates == [r 2])
    let shuffle ← play? book searching (.findCards .one [r 2])
    let done ← play? book shuffle (.shuffleOutcome [r 3,r 1])
    return done.library .one == [r 3,r 1] &&
      (done.board.lookup (r 2).next).any (·.zone == .hand .one)) = some true := by decide +kernel

/-- Reinforce pays its discard on activation and gives the targeted
battlefield creature the printed number of counters at resolution. -/
theorem reinforce_target : (do
    let face := {grizzlyBears with abilities := [.text (.reinforce 2 {})]}
    let s : State Text := {cards := [card face .hand,card grizzlyBears (.battlefield .two) .two]}
    guard ((play? book s (activate 0 [.object (r 0)])).isNone)
    let paid ← play? book s (activate 0 [.object (r 1)])
    let done ← replay book paid passes
    return paid.cards[0]?.any (·.place == .graveyard) &&
      done.cards[1]?.any (fun c => c.counters.count .plusOne == 2)) = some true := by decide +kernel

/-- A real cycling discard supplies mayhem for that incarnation and turn.
Putting the card in the graveyard by a later move gives a fresh incarnation. -/
theorem mayhem_uses_discard_turn : (do
    let mayhem := GraveyardCast.mayhem (some {mana.generic := 1})
    let method := CastMethod.fromGraveyard 1 mayhem
    let face := {grizzlyBears with
      abilities := [.cycling {},.graveyardCast mayhem]
      cost := some {generic := 5}}
    let s : State Text := {turn := 6, mana := ⟨[.colorless],[]⟩, cards := [card face .hand,card forest .library]}
    let cycled ← play? book s (activate 0)
    let ready ← replay book cycled passes
    let ref := (r 0).next
    let buried := s.moveToTop (r 0) .graveyard
    let back := (ready.moveToTop ref .exile).moveToTop ref.next .graveyard
    guard (!isLegal book buried .one (.cast ref [] method) &&
      !isLegal book {ready with turn := ready.turn + 1} .one (.cast ref [] method) &&
      !isLegal book {ready with step := .upkeep} .one (.cast ref [] method) &&
      !isLegal book back .one (.cast ref.next.next [] method))
    let paid ← play? book ready (.act .one (.cast ref [] method) {spent := [.colorless]})
    let stopped ← counterSpell? paid ref.next book
    return stopped.cards[0]?.any (fun c => c.place == .graveyard && c.discardedOn.isNone)) =
    some true := by decide +kernel

/-- Costless mayhem opens the graveyard as a land or spell origin. It
keeps the land allowance and permits a separate spell alternative. -/
theorem costless_mayhem_play : (do
    let web := StackCastAlternative.webSlinging {}
    let meadow := {forest with abilities := .graveyardCast (.mayhem none) :: forest.abilities}
    let spider := {grizzlyBears with abilities := [.graveyardCast (.mayhem none), .stackAlternative web]}
    let s : State Text := {cards := [card meadow .hand,card spider .hand,
      {card grizzlyBears (.battlefield .one) with tapped := true}]}
    let ready := (s.discardCard (r 0) book).discardCard (r 1) book
    let land := Action.playLand (r 0).next
    let choose : AnnouncementChoices := {zonePayments := [(0,r 2)]}
    guard (!isLegal book {ready with landsPlayed := ⟨1,0⟩} .one land)
    let played ← play? book ready (.act .one land)
    let stack ← play? book played (.act .one
      (.cast (r 1).next [] (.usingAlternative (.stack 1) web) choose))
    return played.landsPlayed.one == 1 && stack.cards[2]?.any (·.place == .hand) &&
      stack.cards[1]?.any (fun c => c.castRecord.any (·.origin == some (.graveyard .one)))) =
    some true := by decide +kernel

end Qedh.Tests.HandAbilities
