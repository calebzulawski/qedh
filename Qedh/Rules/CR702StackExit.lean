import Qedh.Rules.CR613Layers

namespace Qedh

/-- CR 702.34a, 702.133a, 702.180a, 702.196a. These replacements read the
inherited casting decision. Jump-start also checks the spell's own cast record. -/
def Card.stackExitExileAbility? (c : Card α) : Option GraveyardCast := do
  let .stack .. := c.place | none
  let .byAction (.fromGraveyard _ permission) ← c.castingChoice | none
  let _ ← c.declaredCost
  match permission with
  | .flashback .. | .flashbackManaCost | .harmonize _ | .beamMeUp _ => some permission
  | .jumpStart => if c.castRecord.isSome then some permission else none
  | .escape .. | .retrace | .mayhem _ | .aftermath => none

/-- CR 702.127a. Aftermath uses the actual origin even if an effect supplied
the cast. Each replacement requires the relevant ability on the stack. -/
def State.exilesOnStackExit (s : State α) (r : Ref) (before : Option (Board α)) : Bool :=
  ((s.cards[r.slot]?).filter (·.generation == r.generation)).any fun c =>
    let has := fun permission =>
      (Board.lookup (match before with | some b => b | none => s.board) r).any fun spell =>
        spell.values.face.abilities.any (fun a => a.graveyardCast? == some permission)
    c.stackExitExileAbility?.any has ||
      ((c.place.zone c.owner) == .stack && c.declaredCost.isSome &&
        c.castRecord.any (fun cast => cast.origin.any (·.kind == .graveyard)) && has .aftermath)

end Qedh
