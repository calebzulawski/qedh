import QedhTests.XMage.Snapshot
import Qedh.Play

namespace Qedh.Tests.ZoneReplacements
open Cards

private def r (slot : Nat) : Ref := ⟨slot,0⟩
private def card (face : Face Text) (owner : Player) (place : Place) : Card Text := {printed := face, owner, place}

private def exileOpposingCreatures : Ability Text :=
  .exileInsteadOfGraveyard {owner := .opponents, object := .both .isCard (.hasType .creature)}

/-- CR 122.1h. Any positive number of finality counters gives precisely
the same replacement. Only a battlefield departure to a graveyard qualifies. -/
theorem one_finality_effect (c : Card α) (to : Place) :
    (c.counterDestination .graveyard = .exile ↔
      c.place.zone c.owner = .battlefield ∧ .finality ∈ c.counters) ∧
    ({c with counters := .finality :: .finality :: c.counters}).counterDestination to =
      ({c with counters := .finality :: c.counters}).counterDestination to := by
  constructor
  · simp [Card.counterDestination]
  · simp [Card.counterDestination]

/-- A granted replacement works as soon as the source has it. Removing it
before the move restores the original destination. Reordering an existing
graveyard card supplies no zone change for either state to replace. -/
theorem live_ability :
    let base : State Text := {cards := [card forest .one (.battlefield .one),
      card grizzlyBears .two .hand,card grizzlyBears .two .graveyard]}
    let grant : Effect Text := {
      layer := .ability, timestamp := 1, selector := .ref (r 0)
      change := .grantAbilities [exileOpposingCreatures] }
    let remove : Effect Text := {layer := .ability,timestamp := 2,selector := .ref (r 0),change := .setAbilities []}
    let active := {base with effects := [grant]}
    let inactive := {base with effects := [grant,remove]}
    active.board.graveyardDestination (r 1) = .exile ∧ inactive.board.graveyardDestination (r 1) = .graveyard ∧
    ((active.moveToTop (r 2) .graveyard).board.lookup (r 2)).any (·.zone == .graveyard .two) := by decide

private def casualties : State Text :=
  let source := {grizzlyBears with abilities := [exileOpposingCreatures]}
  let observer := {grizzlyBears with abilities := [.text (.triggered (.dies .any) {})]}
  {cards := [{card source .one (.battlefield .one) with damage := 2},
    {card grizzlyBears .two (.battlefield .one) with damage := 2},
    {card grizzlyBears .two (.battlefield .two) with damage := 2,kind := .token},
    card observer .one (.battlefield .one)]}

set_option maxRecDepth 5000 in
/-- The source leaves in the same batch as a stolen card and a token. The
card's owner determines the replacement. Only the two actual deaths trigger. -/
theorem simultaneous_departures :
    (play? book casualties (.stateBased [1])).isNone ∧
    (play? book casualties (.stateBased [])).any (fun s =>
      s.cards[0]?.any (·.place == .graveyard) && s.cards[1]?.any (·.place == .exile) &&
      s.cards[2]?.any (·.place == .graveyard) && s.creatureDeathsThisTurn == 2 &&
      (s.waiting.filterMap (·.origin.subject?)).length == 2 &&
      (s.waiting.filterMap (·.origin.subject?)).contains (r 0) && (s.waiting.filterMap (·.origin.subject?)).contains (r 2)) := by decide

/-- Sacrificing a creature can still pay a cost when the creature is exiled.
The sacrifice trigger and the payment receipt both record its actual destination. -/
theorem sacrifice_payment :
    let source := {grizzlyBears with abilities := [exileOpposingCreatures,
      .text (.triggered (.sacrifices .everyone) {}), .text (.triggered (.dies .any) {})]}
    let s : State Text := {cards := [card source .one (.battlefield .one),
      card grizzlyBears .two (.battlefield .one)]}
    let cost : BoundZoneCost := ⟨0, .choose .sacrifice .any, r 1⟩
    (cost.pay? book s .one).any (fun (next, receipt, _) =>
      receipt == ⟨0, .sacrifice, r 1, .battlefield, .exile, none⟩ &&
      next.creatureDeathsThisTurn == 0 &&
      next.waiting.map (·.origin) == [.trigger (.sacrifices .everyone) (.sacrificed .one (r 1) .exile [])]) := by decide

private def milling : Option (State Text) :=
  let source := {grizzlyBears with abilities := [exileOpposingCreatures,
    .text (.activated {} {instructions := [.millCards (.one (.specified .two)) 3]})]}
  let s : State Text := {cards := [card source .one (.battlefield .one), card forest .two .library,
    {card grizzlyBears .two .library with position := 1}, {card forest .two .library with position := 2}]}
  replay book s [.act .one (.activate (r 0) 1 []),.act .one .pass,.act .two .pass]

set_option maxRecDepth 5000 in
/-- The owner orders exactly the graveyard arrivals. All three cards stay in
the library until the choice is answered and then move in the same event. -/
theorem mill_order :
    milling.any (fun s => Play.decision s book == .orderGraveyard .two [r 1,r 3] &&
      (s.board.inZone (.library .two)).length == 3 &&
      (play? book s (.orderGraveyard .two [r 2,r 1,r 3])).isNone &&
      (play? book s (.orderGraveyard .two [r 3,r 1])).any (fun done =>
        (done.board.inZone (.graveyard .two)).map Object.ref == [(r 3).next,(r 1).next] &&
        (done.board.inZone .exile).map Object.ref == [(r 2).next])) = true := by decide +kernel

#guard milling.any (fun s => (XMage.roundTripState s).toOption == some s)

end Qedh.Tests.ZoneReplacements
