import Qedh.Rules.CR305Lands
import Qedh.Rules.CR601Proposal
import Qedh.Rules.CR712DoubleFaced

namespace Qedh

/-- CR 701.18b. Classify the face the player proposes to play. -/
inductive CardPlayKind | land | spell
  deriving DecidableEq, Repr

def Face.playKind? (face : Face α) : Option CardPlayKind :=
  if face.types.contains .land then some .land
  else if spellType face then some .spell else none

theorem Face.play_as_land_iff (face : Face α) :
    face.playKind? = some .land ↔ .land ∈ face.types := by
  by_cases h : .land ∈ face.types <;> simp [playKind?,h] <;> split <;> simp_all

theorem Face.play_as_spell_iff (face : Face α) :
    face.playKind? = some .spell ↔ spellType face = true := by
  by_cases h : .land ∈ face.types
  · simp [playKind?, spellType, h]
  · cases hs : spellType face <;> simp [playKind?, h, hs]

/-- The instruction supplies origin and timing. A land still needs an unused play
on its player's turn. A spell's targets, prohibitions, and costs are checked
against its proposal when the player submits the answer. -/
def cardPlayQuestion? [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (p : Player) (o : Object α) (mode : CardPlayMode) (price : CastPrice) : Option (ResolutionQuestion α) := do
  guard (o.card.kind == .card && o.zone != .stack && o.zone != .battlefield)
  let face := match mode with | .play => CastFace.front | .cast face => face
  let proposed ← match face with
    | .front => some o.values.face
    | .transformed => book.transformingBack? o.card
  match ← proposed.playKind? with
  | .land =>
    guard (mode == .play)
    let _ ← playLandFrom? book ⟨s,s.board,p⟩ o (.resolving origin)
    return .playLand o.ref
  | .spell => return .castOfferedCard o.ref o.zone face price

/-- Bind the remaining incarnations. When the instruction resumes, their
permissions are checked against the position left by the preceding play. -/
private def remainingPlays (p : Player) (cards : List Ref) (mode : CardPlayMode)
    (price : CastPrice) (zone : Option ZoneKind) : List BoundInstruction :=
  if cards.isEmpty then [] else
    [⟨[.objectsResult], .offerCardPlays (.specified p) (.bound .boundObjects) mode price zone,
      ⟨[.objects cards],rfl⟩,none⟩]

/-- CR 608.2g. The player chooses the order of multiple offered spells.
The chosen play and every remaining offer finish inside this resolution. -/
def offerCardPlays [DecidableEq α] (book : Rulebook α) (s : State α) (origin : StackObject α)
    (p : Player) (refs : List Ref) (mode : CardPlayMode) (price : CastPrice) (zone : Option ZoneKind) : State α :=
  let cards := refs.eraseDups
  let b := s.board
  let offers := cards.filterMap fun r => do
    let o ← b.lookup r
    guard (zone.all (· == o.zone.kind))
    return (r, ← cardPlayQuestion? book s origin p o mode price)
  let remaining := fun rs => remainingPlays p rs mode price zone
  match offers with
  | [] => s
  | [(r,q)] => {s with resolutionPrompt := some ⟨p,q,origin,remaining (cards.erase r)⟩}
  | _ =>
    let branches := offers.map fun (r,_) =>
      (r, ChoiceContinuation.instructions (remaining [r] ++ remaining (cards.erase r)))
    {s with resolutionPrompt := some ⟨p,.instructionChoice (.object ⟨branches⟩),origin,[]⟩}

end Qedh
