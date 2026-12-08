import QedhTests.XMage.Snapshot

namespace Qedh.Tests.LoyaltyDefense
open Cards

private def r (slot : Nat) (gen := 0) := Ref.mk slot gen
private def card (f : Face Text) (z : Place) : Card Text := {printed := f,owner := .one,place := z}
private def observe (s : State Text) (r : Ref) (which : CounterCharacteristic) :=
  (s.board.lookup r).bind (·.counterCharacteristic? which)
private def dual : Face Text where
  name := "Two characteristics"
  types := [.planeswalker,.battle]
  startingLoyalty := .variable
  startingDefense := 4

theorem printed_and_current : (do
    let printed : CardPrinting Text := {oracle := dual, fields := [⟨.loyalty,"X",.lowerRight⟩,⟨.defense,"4",.lowerRight⟩]}
    guard (printed.counterBox .loyalty == ["X"] && printed.counterBox .defense == ["4"])
    let hand : State Text := {cards := [card dual .hand]}
    guard (observe hand (r 0) .loyalty == some 0 && observe hand (r 0) .defense == some 4)
    let stack : State Text := {cards := [{card dual (.stack .one) with announcedX := 3}]}
    guard (observe stack (r 0) .loyalty == some 3)
    let entered ← enterBattlefield? book stack (r 0) .one
    let ref := r 0 1
    guard (observe entered ref .loyalty == some 3 && observe entered ref .defense == some 4)
    let hit := entered.edit ref (fun c => (c.changeCounters .loyalty (-2)).changeCounters .defense (-3))
    guard (observe hit ref .loyalty == some 1 && observe hit ref .defense == some 1)
    let left := hit.moveToTop ref .hand
    return (observe left (r 0 2) .loyalty,observe left (r 0 2) .defense)) = some (some 0,some 4) := by decide

theorem cast_with_starting_x : (do
    let f := {dual with cost := some {symbols := [.variable]}}
    let start : State Text := {cards := [card f .hand],mana := ⟨List.replicate 3 .colorless,[]⟩}
    let move ← Play.prepareCast? book start .one (r 0) (choices := {x := 3})
    let stack ← play? book start move
    guard (observe stack (r 0 1) .loyalty == some 3)
    let done ← replay book stack [.act .one .pass,.act .two .pass]
    return (observe done (r 0 2) .loyalty, observe done (r 0 2) .defense)) =
      some (some 3,some 4) := by decide

theorem entry_ability_removed : (do
    let remove : Effect Text := {layer := .ability,selector := .inZone .battlefield,timestamp := 1,change := .setAbilities []}
    let before : State Text := {cards := [{card dual (.stack .one) with announcedX := 3}],effects := [remove]}
    let entered ← enterBattlefield? book before (r 0) .one
    let o ← entered.board.lookup (r 0 1)
    return (o.card.counters,o.counterCharacteristic? .defense)) = some ([],some 0) := by decide

private def loyalty (symbol : LoyaltySymbol) (body : AbilityBody := {}) : Ability Text :=
  .text (.activated {loyalty := some symbol} body)
private def walker : Face Text where
  name := "Loyalty witness"
  types := [.planeswalker]
  startingLoyalty := 3
  abilities := [loyalty 1, loyalty (.fixed (-4)), loyalty .minusX
    {instructions := [.dealDamage ⟨.source,.player (.specified .two),.announcedX⟩]}, .text (.activated {} {})]
private def surcharge : Ability Text := .text (.staticRules {costRules := [
  {subject := .loyaltyAbility,players := .controller,objects := .hasType .planeswalker,change := .loyalty 1}]})

-- CR 606.5's Carth example tests the modifier on both a positive and a negative symbol.
private def charged (extras : List (Ability Text)) : State Text :=
  {cards := [{card walker (.battlefield .one) with counters := List.replicate 3 .loyalty},
    card {grizzlyBears with abilities := extras} (.battlefield .one)]}

theorem combined_cost : (do
    let start := charged [surcharge]
    let plus ← play? book start (.act .one (.activate (r 0) 0 []))
    let minus ← play? book start (.act .one (.activate (r 0) 1 []))
    let twice ← play? book (charged [surcharge,surcharge]) (.act .one (.activate (r 0) 1 []))
    let other ← play? book start (.act .one (.activate (r 0) 3 []))
    guard ((play? book (charged []) (.act .one (.activate (r 0) 1 []))).isNone)
    return (observe plus (r 0) .loyalty,observe minus (r 0) .loyalty,
      observe twice (r 0) .loyalty,observe other (r 0) .loyalty)) =
      some (some 5,some 0,some 1,some 3) := by decide

theorem variable_loyalty :
    let activate := fun n => Move.act .one (.activate (r 0) 2 [] {x := n})
    (do
      let start := charged [surcharge]
      guard ((play? book start (activate 5)).isNone)
      let s ← play? book start (activate 4)
      let top ← s.stack.head?
      guard (top.announcedX == 4 && observe s (r 0) .loyalty == some 0)
      -- The state-based action puts the source in the graveyard before its ability resolves.
      let done ← play? book s (.stateBased [0])
      let done ← replay book done [.act .one .pass,.act .two .pass]
      return (done.life.two,observe done (r 0 1) .loyalty)) = some (16,some 3) := by decide

theorem symbols :
    [LoyaltySymbol.fixed 1,.fixed (-4),.minusX,0].map LoyaltySymbol.direction = [.up,.down,.down,.neutral] ∧
    [LoyaltySymbol.fixed 1,.fixed (-4),.minusX,0].map LoyaltySymbol.inscription = ["+1","-4","-X","0"] ∧
    walker.abilities.map (Ability.loyaltySymbol? book) = [some 1,some (.fixed (-4)),some .minusX,none] := by decide

-- Replay snapshots accept the original numeric boxes and costs. A variable
-- symbol and its locked cost declaration survive a mid-stack round trip.
#guard (do
  let n ← (Lean.fromJson? (α := StartingNumber) (Lean.toJson (3 : Nat))).toOption
  let old ← (Lean.fromJson? (α := LoyaltySymbol) (Lean.toJson (-4 : Int))).toOption
  let x ← (Lean.fromJson? (α := StartingNumber) (Lean.toJson StartingNumber.variable)).toOption
  let stack ← play? book (charged [surcharge]) (.act .one (.activate (r 0) 2 [] {x := 2}))
  let saved ← (XMage.roundTripState stack).toOption
  return n == .fixed 3 && old == .fixed (-4) && x == .variable && saved == stack) == some true

-- Older activation snapshots store only the fixed component of a mana cost.
#guard (do
  let fixed : Cost := {generic := 2}
  let printed : ActivationCost := {mana := {toCost := fixed, symbols := [.variable, .phyrexian .blue]}}
  let encoded := Lean.toJson printed
  let legacy ← (Lean.fromJson? (α := ActivationCost) (encoded.setObjVal! "mana" (Lean.toJson fixed))).toOption
  let current ← (Lean.fromJson? (α := ActivationCost) encoded).toOption
  return legacy == {printed with mana := fixed} && current == printed) == some true

end Qedh.Tests.LoyaltyDefense
