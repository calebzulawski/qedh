import Qedh.Proposal

namespace Qedh

/-- CR 702.188a, 702.190a. The alternative starts with one controlled
creature return, with its eligibility checked during payment. -/
def StackCastAlternative.returnCost? : StackCastAlternative → Option ZoneCost
  | .webSlinging _ => some (.choose .returnToHand (.both (.hasType .creature) .tapped))
  | .sneak _ => some (.choose (.returnToHand .unblockedAttacker) (.hasType .creature))
  | .spectacle _ | .prowl _ | .surge _ => none

def StackCastAlternative.matchesAbility (permission : StackCastAlternative)
    (where_ : CastAbilityLocation) (original spell : Object α) : Bool :=
  match where_ with
  | .stack index => (spell.values.face.abilities[index]?.bind Ability.stackAlternative?) == some permission
  | .origin index => (original.values.face.abilities[index]?.any fun
      | .stackAlternative rule (some _) => rule == permission
      | _ => false) && spell.values.face.abilities.any (fun a => a.stackAlternative? == some permission)

def Object.stackAlternatives (o : Object α) (atOrigin : Bool) : List (CastAbilityLocation × StackCastAlternative) :=
  o.values.face.abilities.zipIdx.filterMap fun (ability,index) => do
    let .stackAlternative permission granted := ability | none
    guard (!atOrigin || granted.isSome)
    return (if atOrigin then .origin index else .stack index, permission)

def Object.stackAlternativeCostOccurrences (spell : Object α) : List CostOccurrence :=
  match spell.card.castingChoice with
  | some (.byAction (.usingAlternative loc permission _)) =>
    let index := match loc with | .origin i | .stack i => i
    permission.returnCost?.toList.map fun cost => ⟨⟨spell.ref,index,0⟩,.additionalMove cost⟩
  | _ => []

/-- CR 702.190b, 707.10. The copied casting choices include the return
receipt. A specified defender is checked again as the permanent enters. -/
def Object.sneakEntry? (spell : Object α) : Option ReturnedPermanent := do
  let .sneak _ ← spell.card.stackAlternative? | none
  let d ← spell.card.declaredCost
  let receipt ← d.zoneChanges.find? (·.component == 0)
  receipt.returned

end Qedh
