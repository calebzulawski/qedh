import Qedh.Rules.CR701Transform

namespace Qedh

/-- CR 502.2, 732.2. The count is from the previous active player,
even when that player gets the next turn as well. -/
def DayNight.afterTurn (designation : Option DayNight) (casts : Nat) : Option DayNight :=
  match designation with
  | some .day => some (if casts == 0 then .night else .day)
  | some .night => some (if casts ≥ 2 then .day else .night)
  | none => none

@[simp] theorem DayNight.noDesignation_afterTurn (casts : Nat) :
    DayNight.afterTurn none casts = none := rfl

theorem DayNight.day_becomes_night_iff (casts : Nat) :
    DayNight.afterTurn (some .day) casts = some .night ↔ casts = 0 := by
  simp [afterTurn]

theorem DayNight.night_becomes_day_iff (casts : Nat) :
    DayNight.afterTurn (some .night) casts = some .day ↔ 2 ≤ casts := by
  simp [afterTurn]

private def Keyword.isDayNightBound (keyword : Keyword) : Bool :=
  keyword == .daybound || keyword == .nightbound

/-- Check possible sources before deriving the battlefield. Copy effects and
continuous ability grants can supply either keyword. -/
def Ability.canSupplyDayNight : Ability α → Bool
  | .keyword k => k.isDayNightBound
  | .bearerGrants _ granted => granted.canSupplyDayNight
  | .continuous rule _ => (rule.change :: rule.additional).any fun
    | .keyword k => k.isDayNightBound
    | _ => false
  | _ => false

def State.hasPossibleDayNightSource (s : State α) : Bool :=
  s.cards.any (fun card =>
    (card.place.zone card.owner).isPublic && !card.ceased && card.phasedOut.isNone &&
      (card.characteristicFace.abilities.any Ability.canSupplyDayNight ||
        card.entryForms.any (fun (_, form) => form.keywords.any Keyword.isDayNightBound))) ||
    s.effects.any fun effect =>
      effect.supplies Ability.canSupplyDayNight ||
        effect.anyChange (fun
          | .grantKeyword k => k.isDayNightBound
          | .entryForm form => form.keywords.any Keyword.isDayNightBound
          | _ => false)

/-- CR 702.145d,g. While the game has neither designation, daybound
takes precedence if both keywords are present. -/
def Board.initialDayNight? (board : Board α) : Option DayNight :=
  if board.any (fun o => o.zone == .battlefield && o.values.face.keywords.contains .daybound) then some .day
  else if board.any (fun o => o.zone == .battlefield && o.values.face.keywords.contains .nightbound) then some .night
  else none

/-- CR 702.145c,f. Only permanents with the qualifying keyword on the
relevant physical side attempt a transformation. -/
def Board.dayNightTransformations (board : Board α) (designation : DayNight) : List Ref :=
  board.filterMap fun object =>
    let back := object.card.backFaceUp.isSome
    let keyword := if designation == .day then Keyword.nightbound else .daybound
    if object.zone == .battlefield && back == (designation == .day) &&
      object.values.face.keywords.contains keyword then some object.ref else none

/-- CR 702.145b and 701.27j. Entering with the back face up is not a
transformation event. The resulting face must be able to enter. -/
def State.dayboundArrival? (s : State α) (book : Rulebook α) (ref : Ref) : Option (State α) := do
  if s.dayNight != some .night then return s
  let some object := s.board.lookup ref | return s
  if object.card.kind != .card || object.card.backFaceUp.isSome ||
    !object.values.face.keywords.contains .daybound then return s
  let some back := book.physicalBack? object.card | return s
  guard (!back.types.any [CardType.instant, .sorcery].contains)
  return s.edit ref fun c => {c with backFaceUp := some back}

end Qedh
