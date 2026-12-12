import Qedh.Costs

namespace Qedh

def SpellAddition.key : SpellAddition → SpellAdditionKey
  | .kicker id .. => .kicker id
  | .bargain id => .bargain id
  | .buyback id _ => .buyback id
  | .conspire id => .conspire id
  | .teamwork id _ => .teamwork id

def SpellAddition.repeatable : SpellAddition → Bool
  | .kicker _ _ repeats => repeats
  | _ => false

/-- CR 702.33d–f, 702.166b–c. Count all kicker payments or just the
announcements for the linked cost. -/
def SpellAdditionCount.eval (which : SpellAdditionCount) (choices : List SpellAdditionChoice) : Nat :=
  choices.countP fun cost => match which, cost.key with
    | .kicked, .kicker _ => true
    | .specific key, paid => key == paid
    | _, _ => false

def SpellAdditionTest.holds (test : SpellAdditionTest) (choices : List SpellAdditionChoice) : Bool :=
  decide (0 < test.cost.eval choices) == test.paid

end Qedh
