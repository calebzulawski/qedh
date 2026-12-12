import Qedh.Rules.CR716InsetCasting

namespace Qedh

/-- CR 709.1–2. A split printing represents one physical card. -/
def OracleCardFaces.splitCard? (faces : OracleCardFaces α) (owner : Player) (place : Place) :
    Option (Card α) := do
  guard (faces.layout == .split)
  return {printed := faces.front, splitRight := some faces.alternative, owner, place}

/-- Deck lists identify a registered split printing by its left-hand name.
The deck entry keeps its own printed markings. -/
def Rulebook.withSplitHalf (book : Rulebook α) (card : Card α) : Card α :=
  if card.splitRight.isSome then card else
    match book.oracleCardFaces.find? (fun pair => pair.layout == .split && pair.front.rulesName == card.printed.rulesName) with
    | none => card
    | some pair => {card with splitRight := some pair.alternative}

/-- CR 702.102a, 709.3. Fuse is an additional choice from the caster's hand. -/
def Object.canChooseSplit (card : Object α) (caster : Player) (halves : SplitChoice) : Bool :=
  if card.card.roomFaces?.isSome then halves.door?.isSome else
  let castableHalf := fun (f : Face α) => f.types.any [CardType.instant, .sorcery].contains
  castableHalf card.card.printed && card.card.splitRight.any castableHalf &&
    (halves != .fused || (card.zone == .hand caster && card.values.face.keywords.contains .fuse))

/-- CR 702.127a. Even a resolving instruction cannot cast the aftermath
half from outside a graveyard. -/
def Object.forbidsAftermath (card : Object α) (spellFace : Face α) : Bool :=
  card.zone.kind != .graveyard && spellFace.hasAftermath

def Object.splitCastFaces (card : Object α) (caster : Player) : List CastFace :=
  [SplitChoice.left, .right, .fused].filterMap fun halves => do
    guard (card.canChooseSplit caster halves)
    let face ← card.card.splitFace? halves
    guard (!card.forbidsAftermath face)
    return .split halves

def Object.castFaceCandidates (card : Object α) (caster : Player) : List CastFace :=
  if card.card.splitRight.isSome then card.splitCastFaces caster else
    .front :: (card.card.castableInset?.map fun inset => CastFace.inset inset.kind).toList

/-- CR 709.3a. Use the proposed half's characteristics for timing and
keep the original zone and reference for search-time permissions. -/
def Object.forCastTiming (original spell : Object α) : Object α :=
  if original.card.splitRight.isSome || (original.card.inset.isSome && spell.card.castInset.isSome) then
    {original with values := spell.values}
  else original

/-- CR 709.5c, 709.5f–g. A door choice must change a designation of a
live permanent with a shared type line. -/
def Object.roomDoorOptions (room : Object α) (change : DoorChange) : List Door :=
  if room.zone != .battlefield || room.values.room.isNone then [] else
    [Door.left, .right].filter fun door => room.card.unlockedDoors.has door == (change == .lock)

def Object.unlockPrice? (room : Object α) (door : Door) : Option PrintedManaCost := do
  guard ((room.roomDoorOptions .unlock).contains door)
  let faces ← room.values.room
  (faces.door door).cost

@[simp] theorem Object.forCastTiming_ref (original spell : Object α) :
    (original.forCastTiming spell).ref = original.ref := by
  unfold Object.forCastTiming
  split <;> rfl

@[simp] theorem Rulebook.withSplitHalf_place (book : Rulebook α) (card : Card α) :
    (book.withSplitHalf card).place = card.place := by
  unfold Rulebook.withSplitHalf
  split
  · rfl
  · split <;> rfl

end Qedh
