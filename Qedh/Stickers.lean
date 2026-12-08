import Qedh.Abilities

namespace Qedh

/-- Printed sticker information. Ability stickers use the ordinary card-ability vocabulary. -/
inductive StickerText (α : Type)
  | name (words : String)
  | ability (first : Ability α) (others : List (Ability α) := [])
  | powerToughness (stats : Stats)
  | art (image : String)
  deriving DecidableEq, Repr

def StickerText.kind : StickerText α → StickerKind
  | .name _ => .name | .ability .. => .ability | .powerToughness _ => .powerToughness | .art _ => .art

def StickerText.abilities : StickerText α → List (Ability α)
  | .ability a rest => a :: rest | _ => []

def StickerText.stats? : StickerText α → Option Stats
  | .powerToughness pt => some pt | _ => none

structure Sticker (α : Type) where
  text : StickerText α
  tickets : Nat := 0
  deriving DecidableEq, Repr

structure StickerSheet (α : Type) where
  number : Nat
  stickers : List (Sticker α)
  deriving DecidableEq, Repr

structure PlacedSticker (α : Type) where
  id : StickerId
  printed : Sticker α
  timestamp : Nat
  /-- Count of preceding words chosen when this name sticker was placed. -/
  afterWords : Nat := 0
  deriving DecidableEq, Repr

/-- Zone entry and component entry refresh timestamps and preserve the
relative order established before the event (CR 613.7k). -/
def PlacedSticker.retimestamp (marks : List (PlacedSticker α)) (firstTime : Nat) : List (PlacedSticker α) :=
  let ordered := orderedBy (fun a b => a.timestamp ≤ b.timestamp) marks
  ordered.zipIdx.map fun (mark, i) => {mark with timestamp := firstTime + i}

/-- CR 123.6a. Only spaces delimit words, and an underscore-only blank isn't a word. -/
def nameWords (s : String) : List String :=
  let prepend := fun (c : Char) (words : List (List Char)) =>
    if c == ' ' then [] :: words else match words with
    | [] => [[c]]
    | word :: rest => (c :: word) :: rest
  (s.toList.foldr prepend []).filterMap fun w =>
    if w.all (· == '_') then none else some (String.mk w)

def insertNameSticker (base words : String) (after : Nat) : String :=
  let old := nameWords base
  String.intercalate " " (old.take after ++ nameWords words ++ old.drop after)

def StickerText.letterCount (text : StickerText α) (letters : List Char) : Nat :=
  match text with
  | .name words => words.toList.countP fun c => (letters.map Char.toUpper).contains c.toUpper
  | _ => 0

def StickerText.uniqueVowels (text : StickerText α) : Nat :=
  (['A','E','I','O','U','Y'].filter fun c => text.letterCount [c] > 0).length

def StickerText.measure (text : StickerText α) : StickerMetric → Int
  | .letters which => text.letterCount which.toList
  | .uniqueVowels => text.uniqueVowels
  | .power => (text.stats?.map Stats.power).getD 0
  | .toughness => (text.stats?.map Stats.toughness).getD 0

end Qedh
