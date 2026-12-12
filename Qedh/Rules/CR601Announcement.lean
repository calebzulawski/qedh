import Qedh.Rules.CR307Timing
import Qedh.Rules.CR709SplitCards
import Qedh.Rules.CR712DoubleFaced
import Qedh.Rules.CR702Splice

namespace Qedh

/-- CR 601.2a. Construct a hypothetical stack for target and payment checks.
The original snapshot remains available to permissions that inspect the origin. -/
def Situation.announce (v : Situation α) (r : Ref) (targets : List Target)
    (choice : CastingChoice := .byAction .ordinary) (x := 0) (backFace : Option (Face α) := none)
    (modes : ModeChoices := []) (targetCounts : List Nat := []) (divisions : List TargetDivision := [])
    (additions : List SpellAdditionChoice := []) (halves : Option SplitChoice := none)
    (inset : Option InsetKind := none) : Situation α :=
  let original := v.board.lookup r
  let cast := {v.castRecord with origin := original.map Object.zone}
  let stackCastGrant : Option StackCastGrant := match choice with
    | .byAction (.fromGraveyard index _) => do
      let ability ← (← original).values.face.abilities[index]?
      let .graveyardCast permission (some time) := ability | none
      return .graveyard permission time
    | .byAction (.usingAlternative (.origin index) _ _) => do
      let ability ← (← original).values.face.abilities[index]?
      let .stackAlternative permission (some time) := ability | none
      return .alternative permission time
    | _ => none
  let game := {v.game.moveToTop r (.stack v.actor targets) (some choice) with window := .announcing v.actor}
  let game := game.edit {r with generation := r.generation + 1} fun c =>
    {c with
      targetCounts, divisions, chosenModes := modes.map printedModeOrder, announcedX := x
      backFaceUp := backFace, splitCast := halves, castInset := inset
      castRecord := some cast, proposedAdditions := additions, stackCastGrant}
  ⟨game, game.board, v.actor⟩

/-- Validate the face selected before moving the card to the stack. -/
def Situation.announceCast? [DecidableEq α] (v : Situation α) (book : Rulebook α)
    (original : Object α) (targets : List Target)
    (choice : CastingChoice := .byAction .ordinary) (choices : AnnouncementChoices := {})
    (modes : ModeChoices := []) (face : CastFace := .front) : Option (Situation α) := do
  let back ← match face with
    | .front => do
      guard original.card.splitRight.isNone
      pure none
    | .transformed => do
      let .byInstruction _ := choice | none
      guard original.card.splitRight.isNone
      pure (some (← book.transformingBack? original.card))
    | .split halves => do
      guard (original.canChooseSplit v.actor halves)
      pure none
    | .inset kind => do
      guard (original.card.splitRight.isNone && original.card.castableInset?.any (·.kind == kind))
      pure none
  let inset := if (original.preparedSource? v.board).isSome then some .preparation else face.insetKind?
  let initial := v.announce original.ref targets choice choices.x back modes choices.targetCounts
    choices.divisions choices.spellAdditions face.splitChoice? inset
  if choices.splices.isEmpty then return initial
  let spell ← initial.board.lookup original.ref.next
  let splices ← spell.bindSplices? initial.board book v.actor choices.splices
  let game := initial.game.edit spell.ref fun c => {c with splices}
  return ⟨game,game.board,v.actor⟩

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
