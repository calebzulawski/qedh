import QedhTests.XMage.Snapshot
import Qedh.Play

namespace Qedh.Tests.CardPlay
open Cards
private def r (i : Nat) : Ref := ⟨i,0⟩

private def card (f : Face Text) (p : Player) (place : Place) : Card Text :=
  {printed := f, owner := p, place}
private def outer (op : Instruction []) := card
  {name := "Play instruction", types := [.instant], abilities := [.text (.spell
    {instructions := [op,.changeLife .controller 1]})]} .one (.stack .one)
private def start (op : Instruction []) (others : List (Card Text)) (active := Player.one) : State Text :=
  {cards := outer op :: others, active, window := .priority active, step := .upkeep}
private def resolve (s : State Text) :=
  replay book s [.act s.active .pass,.act s.active.opponent .pass]

private def playOne : Instruction [] := .offerCardPlay .controller (.specific (r 1)) .play
private def artifactLand := {forest with types := [.artifact,.land], cost := some {}}

set_option maxRecDepth 5000 in
/-- The same instruction can play an opponent's artifact land during upkeep.
It still needs the active player's unused land play. Accepting a land play does
not announce a spell, even when the card also has a spell card type. -/
theorem land_during_resolution : (do
    let before := start playOne [card artifactLand .two .graveyard]
    let asking ← resolve before
    guard (Play.decision asking == .playLand .one (r 1) &&
      (play? book asking (.castOfferedCard .one (some []))).isNone)
    let played ← play? book asking (.chooseLandPlay .one true)
    let declined ← play? book asking (.chooseLandPlay .one false)
    let exhausted ← resolve {before with landsPlayed := .both 1}
    let offTurn ← resolve (start playOne [card artifactLand .two .graveyard] .two)
    let castOnly ← resolve (start (.offerCardPlay .controller (.specific (r 1)) (.cast .front))
      [card artifactLand .two .graveyard])
    guard (played.landsPlayed.one == 1 && played.stack.isEmpty && played.life.one == 21 &&
      (played.board.lookup (r 1).next).any (fun o => o.zone == .battlefield && o.values.controller == some .one) &&
      [declined,exhausted,offTurn,castOnly].all (fun s => s.life.one == 21 && s.stack.isEmpty &&
        (s.board.lookup (r 1)).any (·.zone == .graveyard .two)))
    return declined.landsPlayed.one) = some 0 := by decide +kernel

set_option maxRecDepth 5000 in
/-- Each land play spends a real allowance. Playing the first can make the
second unavailable. Declining it leaves the second play available. -/
theorem recheck_land_allowance : (do
    let op : Instruction [] := .offerCardPlays .controller (.cardsIn .graveyard .controller .isCard) .play
    let group ← resolve (start op [card forest .one .graveyard,card forest .one .graveyard])
    let first ← play? book group (.selectObject .one (r 2))
    let played ← play? book first (.chooseLandPlay .one true)
    let later ← play? book first (.chooseLandPlay .one false)
    guard (played.resolutionPrompt.isNone && played.life.one == 21 &&
      (played.board.lookup (r 1)).any (·.zone == .graveyard .one) &&
      Play.decision later == .playLand .one (r 1) && later.life.one == 20)
    let other ← play? book later (.chooseLandPlay .one true)
    return (played.landsPlayed.one,other.landsPlayed.one,(other.board.inZone .battlefield).map Object.ref)) =
      some (1,1,[(r 1).next]) := by decide +kernel

private def playMilled : Instruction [] :=
  .withMilled (.opponentsOf .controller) (.constant 1)
    (.offerCardPlays .controller (.bound .boundObjects) .play .withoutManaCost)
private def twice := card {grizzlyBears with abilities := [.text (.staticRules {millMultipliers := [(.opponents,2)]})]}
  .one (.battlefield .one)
private def offers := do
  let order ← resolve (start playMilled [card grizzlyBears .two .library,
    {card grizzlyBears .two .library with position := 1},twice] .two)
  play? book order (.orderGraveyard .two [r 2,r 1])

private def playFirst (which other : Ref) : Option (State Text) := do
  let group ← offers
  guard (Play.decision group == .selectObject .one [(r 1).next,(r 2).next] &&
    (play? book group (.selectObject .two which)).isNone &&
    (play? book group (.selectObject .one (r 1))).isNone)
  let first ← play? book group (.selectObject .one which)
  guard (Play.decision first == .castOfferedCard .one which (.graveyard .two) .front .withoutManaCost)
  let second ← play? book first (.castOfferedCard .one (some []))
  guard (Play.decision second == .castOfferedCard .one other (.graveyard .two) .front .withoutManaCost &&
    !isLegal book second .one .pass && second.stack.map StackObject.sourceRef == [which.next,r 0] &&
    second.life.one == 20)
  return second

set_option maxRecDepth 6500 in
/-- CR 608.2g, 701.17d. Both cards milled by the replacement receive the permission.
The caster chooses the order. Each cast goes above the original spell and
the next permission precedes priority. Each card can also be declined. -/
theorem choose_cast_order : (do
    let a := (r 1).next
    let b := (r 2).next
    let ab ← playFirst a b
    let ba ← playFirst b a
    let both ← play? book ab (.castOfferedCard .one (some []))
    let reverseOrder ← play? book ba (.castOfferedCard .one (some []))
    let one ← play? book ba (.castOfferedCard .one none)
    guard (both.life.one == 21 && both.window == .priority .two && both.landsPlayed.one == 0 &&
      (one.board.lookup a).any (·.zone == .graveyard .two))
    return (both.stack.map StackObject.sourceRef, reverseOrder.stack.map StackObject.sourceRef, one.stack.map StackObject.sourceRef)) =
      some ([(r 2).next.next,(r 1).next.next],[(r 1).next.next,(r 2).next.next],[(r 2).next.next]) := by decide +kernel

set_option maxRecDepth 5500 in
/-- A permission with the ordinary price still charges that price. Changing
the offered card's zone or generation invalidates an earlier answer. -/
theorem play_with_printed_cost : (do
    let before := start playOne [card grizzlyBears .two .graveyard]
    let asking ← resolve {before with mana := ⟨[.colored .green,.colorless],[]⟩}
    let pay : Payment := {spent := [.colored .green,.colorless]}
    guard ((play? book asking (.castOfferedCard .one (some []))).isNone &&
      (play? book asking (.castOfferedCard .one none pay)).isNone &&
      (play? book (asking.moveToTop (r 1) .exile) (.castOfferedCard .one (some []) pay)).isNone)
    let paid ← play? book asking (.castOfferedCard .one (some []) pay)
    return (paid.mana.one,paid.stack.map StackObject.controller,paid.life.one)) = some ([],[.one],21) := by decide +kernel

#guard offers.any fun s => (XMage.roundTripState s).toOption == some s
#guard (playFirst (r 1).next (r 2).next).any fun s => (XMage.roundTripState s).toOption == some s

-- Saved exile-casting programs, offers and answers recover the same typed procedure.
open Lean in
#guard Id.run do
  let fields := Json.mkObj [("card",toJson (r 1)),("face",toJson CastFace.transformed),
    ("price",toJson CastPrice.withoutManaCost)]
  let oldPrompt := Json.mkObj [("castFromExile",fields)]
  let oldOp := Json.mkObj [("offerCastFromExile", (fields.setObjVal! "who" (toJson (SinglePlayer.controller (slots := []))))
    |>.setObjVal! "card" (toJson (ObjectOperand.specific (slots := []) (r 1))))]
  let answer := Move.castOfferedCard .one (some [])
  let some data := ((toJson answer).getObjVal? "castOfferedCard").toOption | return false
  return (fromJson? (α := ResolutionQuestion Text) oldPrompt).toOption == some (.castFromExile (r 1) .transformed .withoutManaCost) &&
    (fromJson? (α := Instruction []) oldOp).toOption == some (.offerCastFromExile .controller (.specific (r 1)) .transformed .withoutManaCost) &&
    (fromJson? (α := Move) (Json.mkObj [("castFromExile",data)])).toOption == some answer

end Qedh.Tests.CardPlay
