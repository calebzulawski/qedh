import Qedh.Rules.CR400Zones
import Qedh.Rules.CR712DoubleFaced

namespace Qedh

def State.faceChangeCount (s : State α) (r : Ref) : Nat :=
  ((s.cards[r.slot]?).filter (·.generation == r.generation)).elim 0 Card.faceChanges

/-- CR 701.27g, 701.28f. Only an ability acting on its own source has
the restriction based on prior face changes. -/
def AbilityInstance.allowsFaceChange (a : AbilityInstance α) (o : Object α) : Bool :=
  a.source != o.ref || a.sourceFaceChanges == o.card.faceChanges

/-- CR 701.27a, 701.27d–e, 701.28 and 712.7. Eligibility and the destination
face come from the physical object. Copy effects can still modify either face. -/
def Object.oppositeFace? (book : Rulebook α) (o : Object α) : Option (Face α) := do
  guard (o.zone == .battlefield && (o.card.kind == .card || o.card.kind == .token))
  let back ← book.physicalBack? o.card
  let destination := if o.card.backFaceUp.isSome then o.card.printed else back
  guard (!destination.types.any [CardType.instant, .sorcery].contains)
  return destination

def Object.dayNightBound (o : Object α) : Bool :=
  o.values.face.keywords.any [Keyword.daybound, .nightbound].contains

/-- CR 701.28g. A transform prohibition also applies to conversion.
Read the restriction from the pre-event board even in a simultaneous batch. -/
def Board.forbidsFaceChange [DecidableEq α] (board : Board α) (book : Rulebook α) (object : Object α) : Bool :=
  board.any fun source => source.values.face.abilities.any fun entry =>
    match source.activeText? book entry with
    | some (.staticRules rules) => rules.prohibitions.any fun
      | .transform objects controllers =>
        object.values.controller.any (controllers.includes source.controllerOrOwner) && objects.matches board object
      | _ => false
    | _ => false

/-- CR 701.27c, 701.28c, 613.7g, 712.15. This update gives the object a
new timestamp and retains its reference, counters, attachments and damage. -/
def Card.turnToFace (c : Card α) (face : Face α) (timestamp : Nat) : Card α :=
  {c with backFaceUp := if c.backFaceUp.isSome then none else some face
          faceChanges := c.faceChanges + 1
          objectTimestamp := timestamp}

theorem Card.turnToFace_retains_incarnation (c : Card α) (face : Face α) (timestamp : Nat) :
    let next := c.turnToFace face timestamp
    next.generation = c.generation ∧ next.place = c.place ∧ next.counters = c.counters ∧
      next.attachment = c.attachment ∧ next.damage = c.damage ∧ next.objectTimestamp = timestamp := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Plan every face change on the same board. A normal resolving instruction
respects daybound and nightbound and checks the source's prior face changes. -/
def State.turnFaces [DecidableEq α] (s : State α) (book : Rulebook α) (board : Board α) (objects : List Ref)
    (source : Option (AbilityInstance α) := none) (asDayNight := false) : State α × List Ref :=
  let changes := objects.eraseDups.filterMap fun r => do
    let object ← board.lookup r
    guard ((asDayNight || !object.dayNightBound) && source.all (·.allowsFaceChange object) &&
      !board.forbidsFaceChange book object)
    let face ← object.oppositeFace? book
    return (r, object.controllerOrOwner, face)
  if changes.isEmpty then (s, []) else
    let (active, other) := changes.partition (·.2.1 == s.active)
    let stamp := s.nextEffectTimestamp
    let dated := (active ++ other).zipIdx.map fun ((r, _, face), i) => (r, (face, stamp + i))
    let cards := s.cards.zipIdx.map fun (card, slot) =>
      (dated.lookup ⟨slot, card.generation⟩).elim card fun (face, time) => card.turnToFace face time
    ({s with cards}, changes.map Prod.fst)

theorem State.turnFaces_effects [DecidableEq α] (s : State α) (book : Rulebook α) (board : Board α) (objects : List Ref)
    (source : Option (AbilityInstance α)) (asDayNight : Bool) :
    (s.turnFaces book board objects source asDayNight).1.effects = s.effects := by
  unfold turnFaces
  dsimp only
  split <;> rfl

theorem State.turnFaces_preserves_priority [DecidableEq α] (s : State α) (book : Rulebook α)
    (board : Board α) (objects : List Ref) (source : Option (AbilityInstance α)) (asDayNight : Bool) :
    (s.turnFaces book board objects source asDayNight).1.window = s.window ∧
    (s.turnFaces book board objects source asDayNight).1.passed = s.passed := by
  simp only [turnFaces]
  split <;> exact ⟨rfl, rfl⟩

end Qedh
