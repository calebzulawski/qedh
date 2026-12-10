import Qedh.Rules.CR107Numbers
import Qedh.Rules.CR119Life

namespace Qedh

/-- CR 701.12b,g. Characteristic changes made by one exchange share a timestamp. -/
inductive ExchangeEffect
  | control (permanent : Ref) (controller : Player)
  | stat (creature : Ref) (axis : StatAxis) (value : Int)
  deriving DecidableEq, Repr

def ExchangeEffect.component : ExchangeEffect → Ref × Layer × Modification α
  | .control r p => (r, .control, .setController p)
  | .stat r axis n => (r, .ptSet, .setStat axis n)

structure ExchangePlan where
  effects : List ExchangeEffect := []
  life : List LifeChange := []
  deriving DecidableEq, Repr

/-- Both operands must still exist when the exchange would take place. -/
private def exchangePermanent? (s : State α) (origin : StackObject α) (env : TargetBindings slots)
    (operand : ObjectOperand slots) : Option (Object α) := do
  let o ← operand.live? s origin env
  guard (o.zone == .battlefield)
  return o

inductive ExchangeLocation
  | life (player : Player)
  | stat (creature : Ref) (axis : StatAxis)
  deriving DecidableEq, Repr

def ExchangeValue.measure (s : State α) (origin : StackObject α) (env : TargetBindings slots) :
    ExchangeValue slots → Option (ExchangeLocation × Int)
  | .life who => do
    let p ← who.resolve s origin env
    return (.life p, s.life p)
  | .stat creature axis => do
    let o ← exchangePermanent? s origin env creature
    return (.stat o.ref axis, (← o.creatureStats).get axis)

private def ExchangeLocation.setTo [DecidableEq α] (book : Rulebook α) (s : State α)
    (value : Int) (plan : ExchangePlan) : ExchangeLocation → Option ExchangePlan
  | .life p => do
    let c ← s.board.proposeLifeChange book p (value - s.life p)
    return {plan with life := plan.life ++ [c]}
  | .stat r axis => some {plan with effects := plan.effects ++ [.stat r axis value]}

/-- CR 701.12b. Each new controller is the other permanent's current controller. -/
def ExchangePlan.control? (a b : Ref) (p q : Player) : Option ExchangePlan :=
  if p == q then none else some {effects := [.control a q, .control b p]}

theorem ExchangePlan.control_same (a b : Ref) (p : Player) : control? a b p p = none := by
  simp [control?]

theorem ExchangePlan.control_different (a b : Ref) (p q : Player) (h : p ≠ q) :
    control? a b p q = some {effects := [.control a q, .control b p]} := by
  simp [control?, h]

/-- CR 701.12a–c,g. Read both original values and check both assignments before committing either. -/
def Exchange.plan? [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (env : TargetBindings slots) : Exchange slots → Option ExchangePlan
  | .control left right => do
    let a ← exchangePermanent? s origin env left
    let b ← exchangePermanent? s origin env right
    let p ← a.values.controller
    let q ← b.values.controller
    ExchangePlan.control? a.ref b.ref p q
  | .values left right => do
    let (a, x) ← left.measure s origin env
    let (b, y) ← right.measure s origin env
    let first ← a.setTo book s y {}
    b.setTo book s x first

/-- Exchanging two measured creature characteristics always uses their original signed
values. These assignments persist in layer 7b, including when both axes belong to one creature. -/
theorem Exchange.plan_stats [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (env : TargetBindings slots) (left right : ExchangeValue slots)
    (ha : left.measure s origin env = some (.stat a ax, x))
    (hb : right.measure s origin env = some (.stat b bx, y)) :
    (Exchange.values left right).plan? book s origin env =
      some {effects := [.stat a ax y, .stat b bx x]} := by
  simp [plan?, ha, hb, ExchangeLocation.setTo]

end Qedh
