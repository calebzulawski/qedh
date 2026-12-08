import Qedh.Rules.CR307Timing

namespace Qedh

/-- CR 601.2a. Construct a hypothetical stack for target and payment checks.
The original snapshot remains available to permissions that inspect the origin. -/
def Situation.announce (v : Situation α) (r : Ref) (targets : List Target)
    (choice : CastingChoice := .byAction .ordinary) (x := 0) (backFace : Option (Face α) := none) (modes : ModeChoices := []) (targetCounts : List Nat := []) (divisions : List TargetDivision := []) : Situation α :=
  let game := {v.game.moveToTop r (.stack v.actor targets) (some choice) with window := .announcing v.actor}
  let game := game.edit {r with generation := r.generation + 1} fun c =>
    {c with targetCounts, divisions, chosenModes := modes.map printedModeOrder, announcedX := x, backFaceUp := backFace, castRecord := some v.castRecord}
  ⟨game, game.board, v.actor⟩

/-- The derived board and new spell after proposal. Origin-zone and timing
facts stay available in the original situation. -/
structure ProposedSpell (α : Type) where
  board : Board α
  spell : Object α
  deriving DecidableEq, Repr

def Situation.proposedSpell? (announced : Situation α) (original : Ref) : Option (ProposedSpell α) := do
  let spell ← announced.board.lookup {original with generation := original.generation + 1}
  return ⟨announced.board, spell⟩

end Qedh
