import Qedh.Rules.CR701Reveal

namespace Qedh

structure BoundRevealCost where
  component : Nat
  cost : RevealCost
  source : Ref
  chosen : Option (List Ref)
  deriving DecidableEq, Repr

/-- Choices are indexed by their locked cost. Source and whole-group
payments can be determined without a list supplied by the player. -/
def RevealCost.bindPayments? (costs : List RevealCost) (source : Ref)
    (answers : List (Nat × List Ref)) : Option (List BoundRevealCost) := do
  guard (decide (answers.map Prod.fst).Nodup && answers.all (fun (i, _) => i < costs.length))
  costs.zipIdx.mapM fun (cost, i) => do
    let chosen := answers.lookup i
    match cost with
    | .source _ => guard (chosen.all (· == [source]))
    | .choose _ .all .. => pure ()
    | .choose _ (.count range) .. =>
      let cards ← chosen
      guard (range.admits cards.length && decide cards.Nodup)
    return ⟨i, cost, source, chosen⟩

private def BoundRevealCost.cards? (bound : BoundRevealCost) (b : Board α) (payer : Player) : Option (List Ref) := do
  let eligible := fun (o : Object α) (zone : ZoneKind) (whose : RelativePlayers) =>
    o.card.kind == .card && o.zone.kind == zone && whose.includes payer o.controllerOrOwner
  match bound.cost with
  | .source zone =>
    let source ← b.lookup bound.source
    guard (eligible source zone .controller)
    return [source.ref]
  | .choose filter quantity zone whose =>
    let candidates := (b.filter fun o => eligible o zone whose && filter.matches b o).map Object.ref
    match quantity with
    | .count _ =>
      let cards ← bound.chosen
      guard (cards.all candidates.contains)
      return cards
    | .all =>
      guard (bound.chosen.all fun cards => decide (cards.Perm candidates))
      return candidates

/-- CR 701.20a. The original stack object owns the disclosure. The receipt
also records what was paid, including when a copy later inherits the cost. -/
private def State.recordRevealPayment? (s : State α) (item : StackId) (receipt : PaidRevealGroup) : Option (State α) := do
  let record := fun (declared : CostDeclaration) =>
    {declared with revealPayments := declared.revealPayments ++ [receipt]}
  match item with
  | .spell r =>
    let c ← s.cards[r.slot]?
    guard (!c.ceased && c.generation == r.generation && c.place.zone c.owner == .stack && c.castRecord.isSome)
    let declared ← c.declaredCost
    guard (!(declared.revealPayments.any (·.component == receipt.component)))
    return s.edit r fun card => {card with declaredCost := some (record declared)}
  | .ability id =>
    let entry ← s.stackAbilities.find? (·.ability.id == id)
    let .activation .. := entry.ability.origin | none
    let declared ← entry.ability.declaredCost
    guard (!(declared.revealPayments.any (·.component == receipt.component)))
    let updated := {entry with
      ability := {entry.ability with declaredCost := some (record declared)}
      revealedCards := (entry.revealedCards ++ receipt.cards).eraseDups}
    return {s with stackAbilities := s.stackAbilities.map fun e => if e.ability.id == id then updated else e}

/-- A cost is paid against the live board at its chosen position in the
payment order. The grant is available when observers see the reveal. -/
def BoundRevealCost.pay? [DecidableEq α] (bound : BoundRevealCost) (book : Rulebook α)
    (s : State α) (payer : Player) (item : StackId) : Option (State α) := do
  let cards ← bound.cards? s.board payer
  let recorded ← s.recordRevealPayment? item ⟨bound.component, cards⟩
  return revealCards book recorded payer cards

end Qedh
