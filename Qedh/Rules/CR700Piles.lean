import Qedh.Model

namespace Qedh

def PileMembership.admits (membership : PileMembership) (count : Nat) : Bool :=
  membership.minimum ≤ count && membership.maximum.all (count ≤ ·)

/-- CR 700.3a,d. Only offered objects may be assigned. The bound on each
object counts distinct piles and places no lower bound on a pile's size. -/
def PileOffer.accepts (offer : PileOffer) (piles : List (List Ref)) : Bool :=
  piles.length == offer.count &&
    piles.all (fun pile => decide pile.Nodup && pile.all offer.objects.contains) &&
    offer.objects.all (fun r => offer.membership.admits (piles.filter (·.contains r)).length)

def PileOffer.possible (offer : PileOffer) : Bool :=
  offer.objects.isEmpty || (offer.membership.minimum ≤ offer.count &&
    offer.membership.maximum.all (offer.membership.minimum ≤ ·))

theorem PileOffer.exactly_one (objects : List Ref) (count : Nat) (piles : List (List Ref))
    (accepted : (PileOffer.mk objects count {}).accepts piles = true)
    {object : Ref} (member : object ∈ objects) :
    (piles.filter (·.contains object)).length = 1 := by
  have multiplicity := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp accepted).2) object member
  change (decide (1 ≤ (piles.filter (·.contains object)).length) &&
    decide ((piles.filter (·.contains object)).length ≤ 1)) = true at multiplicity
  simp only [Bool.and_eq_true, decide_eq_true_eq] at multiplicity
  exact Nat.le_antisymm multiplicity.2 multiplicity.1

/-- Read a pile through its original references. Selecting the other piles
takes their union even when the printed instruction permits overlap. -/
def pilesAt (piles : List (List Ref)) (index : Nat) (otherPiles : Bool) : List Ref :=
  match piles[index]? with
  | none => []
  | some selected =>
    if otherPiles then ((piles.eraseIdx index).flatten).eraseDups else selected

end Qedh
