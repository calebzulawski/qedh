import QedhTests.XMage

namespace Qedh.Tests.ResolutionDivisions
open Cards

private def recipients : ObjectSelection [] := .permanents (.hasType .creature)

private def divide (amount : DivisionAmount (NumberExpr [])) (cap : Option Nat := none) : Instruction [] :=
  .divideAmong (.specified .two) amount (some .eachPlayer) (some recipients)
    (.distribute .damage .boundDivision) cap

private def position (instructions : List (Instruction [])) : State Text :=
  let face : Face Text := {
    name := "Division witness", types := [.instant], cost := some {}, abilities := [.text (.spell {instructions})]}
  let hidden := {grizzlyBears with abilities := [.keyword .shroud]}
  {cards := [{printed := face, place := .hand, owner := .one},
             {printed := hidden, place := .battlefield .two, owner := .two}]}

private def cast (s : State Text) := play? book s (.act .one (.cast ⟨0,0⟩ []))
private def resolve (s : State Text) := replay book s [.act .one .pass, .act .two .pass]
private def bear := Target.object ⟨1,0⟩

private def offered : Option (State Text) := do
  let s ← cast (position [.adjustLife .controller .gain (.constant 2),
    divide (.between (.constant 1) (.lifeTotal .controller)) (some 2),
    .adjustLife .controller .gain (.constant 1)])
  guard (s.stack.all fun o => !o.isTargeted && o.divisions.isEmpty)
  resolve s

theorem observes_resolution_position : (do
    let s ← offered
    let .chooseDivision who offer := Play.decision s | none
    return (who,offer,s.life)) =
      some (.two,⟨[.player .one,.player .two,bear],1,22,some 2⟩,⟨22,20⟩) := by decide +kernel

theorem checks_whole_answer : (do
    let s ← offered
    let legal := fun p shares => (play? book s (.chooseDivision p shares)).isSome
    return [legal .one [(bear,1)],legal .two [],legal .two [(bear,0)],legal .two [(bear,23)],
      legal .two [(bear,1),(bear,1)],legal .two [(bear,1),(.player .one,1),(.player .two,1)],
      legal .two [(.object ⟨0,1⟩,1)],legal .two [(.ability 17,1)],legal .two [(bear,1),(.player .two,3)]]) =
    some [false,false,false,false,false,false,false,false,true] := by decide +kernel

/-- The choice can include a permanent with shroud. The caster's final
instruction waits until the other player has committed the whole division. -/
theorem shroud_and_continuation : (do
    let s ← offered
    let result ← play? book s (.chooseDivision .two [(bear,1),(.player .two,3)])
    let creature ← result.board.lookup ⟨1,0⟩
    return (creature.card.damage,result.life,result.stack.isEmpty,result.resolutionPrompt.isNone)) =
      some (1,⟨23,17⟩,true,true) := by decide +kernel

theorem zero_and_exact : (do
    let allowed ← cast (position [divide (.between (.constant 0) (.constant 3))]) >>= resolve
    let required ← cast (position [divide (.exact (.constant 3))]) >>= resolve
    let zero ← cast (position [divide (.exact (.constant 0)),.adjustLife .controller .gain (.constant 1)]) >>= resolve
    return ((play? book allowed (.chooseDivision .two [])).isSome,
      (play? book required (.chooseDivision .two [])).isNone,
      (play? book required (.chooseDivision .two [(bear,2)])).isNone,
      zero.resolutionPrompt.isNone,zero.life.one)) = some (true,true,true,true,21) := by decide +kernel

theorem impossible_division_continues : (do
    let op : Instruction [] := .divideAmong .controller (.exact (.constant 3)) none
      (some (.controlled (.hasType .creature))) (.sequence (.distribute (.counters .plusOne) .boundDivision)
        (.adjustLife .controller .gain (.constant 1)))
    let result ← cast (position [op,.adjustLife .controller .gain (.constant 2)]) >>= resolve
    return (result.resolutionPrompt.isNone,result.life.one)) = some (true,23) := by decide +kernel

private def sampledOffer : Option (State Text) :=
  let op : Instruction [] := .withNumber (.lifeTotal .controller) (.sequence
    (.adjustLife .controller .gain (.constant 3))
    (.divideAmong (.specified .two) (.exact (.bound .boundNumber)) (some .eachPlayer) none
      (.sequence (.distribute .damage .boundDivision)
        (.adjustLife .controller .gain (.bound (TargetRef.boundNumber.weaken .divisionResult))))))
  cast (position [op]) >>= resolve

/-- The controller has 20 life when the quantity is sampled and 23 when the
other player chooses the division. The resumed instruction still reads 20. -/
theorem sample_survives_choice : (do
    let waiting ← sampledOffer
    let .chooseDivision _ offer := Play.decision waiting | none
    let final ← play? book waiting (.chooseDivision .two [(.player .two,20)])
    return (waiting.life.one,offer.minimum,offer.maximum,final.life)) =
      some (23,20,20,⟨43,0⟩) := by decide +kernel

#guard (do
  let s ← sampledOffer
  let loaded ← (XMage.roundTripState s).toOption
  let resumed ← play? book loaded (.chooseDivision .two [(.player .two,20)])
  return loaded == s && resumed.life == ⟨43,0⟩) == some true

private def moveBatch : State Text :=
  let creature : Card Text := {printed := grizzlyBears, owner := .one, place := .battlefield .one}
  {cards := [creature, {creature with kind := .token}, {creature with printed := forest},
    {creature with place := .hand}]}

theorem count_incarnations_before_the_move :
    let s := moveBatch
    let refs : List Ref := [⟨0,0⟩,⟨1,0⟩,⟨2,0⟩,⟨3,0⟩]
    let moved := refs.foldl (fun (st : State Text) r => st.moveToTop r .graveyard) s
    let grave := recordDepartures book s.board moved (refs ++ refs)
    let exiled := recordDepartures book s.board (s.moveToTop ⟨0,0⟩ .exile) [⟨0,0⟩] (some .one)
    grave.creatureDeathsThisTurn = 2 ∧ exiled.creatureDeathsThisTurn = 0 := by decide +kernel

end Qedh.Tests.ResolutionDivisions
