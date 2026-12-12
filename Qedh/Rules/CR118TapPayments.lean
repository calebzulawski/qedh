import Qedh.Rules.CR701Actions

namespace Qedh

/-- CR 118.3, 701.26a. Read the live members of a simultaneous tap payment
on one board, using the current status and characteristics of each member. -/
def TapGroupCost.members? (cost : TapGroupCost) (board : Board α) (payer : Player)
    (source : Ref) (refs : List Ref) : Option (List (Object α)) := do
  guard (decide refs.Nodup && cost.count.admits refs.length)
  let colors := if cost.sharesColorWithSource then (board.lookup source).toList.flatMap
    (·.values.face.colors) else []
  let members ← refs.mapM board.lookup
  guard (members.all fun o => o.zone == .battlefield && o.values.controller == some payer &&
    !o.card.tapped && (!cost.otherThanSource || o.ref != source) && cost.objects.matches board o &&
    (!cost.sharesColorWithSource || o.values.face.colors.any colors.contains))
  guard (cost.minimumPower.all fun n =>
    (members.map (fun o => (o.stat? .power .current).getD 0)).sum ≥ (n : Int))
  return members

structure BoundTapGroup extends PaidTapGroup where
  cost : SpellTapCost
  deriving DecidableEq, Repr

/-- CR 601.2h. Match the choices to their locked components. Eligibility
depends on the board when each group is actually paid. -/
def SpellTapCost.bindPayments? (costs : List SpellTapCost)
    (choices : List (Nat × List Ref)) : Option (List BoundTapGroup) := do
  guard (decide (choices.map Prod.fst).Nodup && choices.all (fun (i, _) => i < costs.length))
  costs.zipIdx.mapM fun (cost, component) => do
    let members := (choices.lookup component).getD []
    guard (decide members.Nodup && cost.group.count.admits members.length)
    return {cost, component, members}

def BoundTapGroup.paySpellTap? [DecidableEq α] (bound : BoundTapGroup) (book : Rulebook α)
    (s : State α) (payer : Player) (spell : Ref) : Option (State α) := do
  let board := s.board
  let source ← board.lookup spell
  guard (source.zone == .stack)
  let locked ← source.card.declaredCost
  let old ← bound.cost.group.members? board payer spell bound.members
  let remembered := s.setPaymentObjects spell
    (old ++ (s.paymentObjects spell).filter fun obj => !(bound.members.contains obj.ref))
  let noted := remembered.edit spell fun card =>
    {card with declaredCost := some {locked with tapPayments := locked.tapPayments ++ [bound.toPaidTapGroup]}}
  return noted.tapObjects bound.members book (some ⟨payer, spell, bound.component, bound.cost.addition⟩)

end Qedh
