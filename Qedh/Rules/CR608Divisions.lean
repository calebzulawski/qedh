import Qedh.Model

namespace Qedh

def DivisionOffer.Legal (offer : DivisionOffer) (shares : List (Target × Nat)) : Prop :=
  (TargetBinding.division shares).fits .divisionResult = true ∧
    (∀ pair ∈ shares, pair.1 ∈ offer.options) ∧
    offer.minimum ≤ (shares.map Prod.snd).sum ∧ (shares.map Prod.snd).sum ≤ offer.maximum ∧
    offer.maximumRecipients.all (shares.length ≤ ·) = true

instance DivisionOffer.decidableLegal (offer : DivisionOffer) (shares : List (Target × Nat)) : Decidable (offer.Legal shares) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- An answer to a pending offer must still name the same object incarnations. -/
def DivisionOffer.LegalIn (offer : DivisionOffer) (board : Board α) (shares : List (Target × Nat)) : Prop :=
  offer.Legal shares ∧ (shares.all fun (t,_) => match t with
    | .object r => (board.lookup r).isSome
    | _ => true) = true

instance DivisionOffer.decidableLegalIn (offer : DivisionOffer) (board : Board α) (shares : List (Target × Nat)) :
    Decidable (offer.LegalIn board shares) := inferInstanceAs (Decidable (_ ∧ _))

/-- An exact amount is exhausted. The choice of subset and shares is made
together, under the eligibility conditions recorded by the resolving effect. -/
theorem DivisionOffer.exact_total (offer : DivisionOffer) (shares : List (Target × Nat))
    (exactAmount : offer.minimum = offer.maximum) (legal : offer.Legal shares) :
    (shares.map Prod.snd).sum = offer.maximum := by
  have lo := legal.2.2.1
  have hi := legal.2.2.2.1
  omega

theorem DivisionOffer.positive_share (offer : DivisionOffer) (shares : List (Target × Nat))
    (legal : offer.Legal shares) (member : (t,n) ∈ shares) : 0 < n := by
  have ok := (Bool.and_eq_true_iff.mp legal.1).2
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ member)).1

end Qedh
