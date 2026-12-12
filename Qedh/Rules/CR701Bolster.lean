import Qedh.Model

namespace Qedh

/-- CR 701.39a. Compare the signed, derived toughness of controlled creatures. -/
def Board.creaturesWithLeastToughness (board : Board α) (player : Player) : List Ref :=
  let creatures := board.filterMap fun object => do
    guard (object.zone == .battlefield && object.values.controller == some player)
    let stats ← object.creatureStats
    pure (object.ref, stats.toughness)
  match (creatures.map Prod.snd).min? with
  | none => []
  | some least => (creatures.filter (·.2 == least)).map Prod.fst

/-- CR 701.39a. Choose during resolution and use the ordinary counter placement rules. -/
def Instruction.bolster (amount : Nat) : Instruction slots :=
  .withSelection (.creaturesWithLeastToughness .controller) (.chooseOne .controller)
    (.putCounters (.bound .boundObjects) .plusOne amount)

end Qedh
