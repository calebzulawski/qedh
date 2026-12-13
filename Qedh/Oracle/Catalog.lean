import Qedh.Cards.Vocabulary
import Qedh.Rules.CR205TypeLine

namespace Qedh.Oracle

inductive Gap
  | layout (name : String)
  | field (name value : String)
  | ability (name oracleText : String)
  deriving DecidableEq, Repr

/-- An ordered ability slot in the Oracle catalog. Pending slots carry their
label and text without providing a game ability. -/
inductive AbilitySlot
  | translated (ability : Ability Cards.Text)
  | pending (name oracleText : String)
  deriving DecidableEq, Repr

def AbilitySlot.translated? : AbilitySlot → Option (Ability Cards.Text)
  | .translated ability => some ability
  | .pending .. => none

def AbilitySlot.gap? : AbilitySlot → Option Gap
  | .translated _ => none
  | .pending name oracleText => some (.ability name oracleText)

/-- Oracle text and import diagnostics belong to the catalog. A draft can
contain usable instructions even when the full face cannot enter play. -/
structure FaceEntry where
  typeLine : String
  oracleText : String
  characteristics : Face Cards.Text
  abilities : List AbilitySlot := []
  fieldGaps : List Gap := []
  deriving DecidableEq, Repr

def FaceEntry.draft (entry : FaceEntry) : Face Cards.Text :=
  {entry.characteristics with abilities := entry.abilities.filterMap AbilitySlot.translated?}

def FaceEntry.gaps (entry : FaceEntry) : List Gap :=
  entry.fieldGaps ++ entry.abilities.filterMap AbilitySlot.gap?

def FaceEntry.withTypeLine (line : Option TypeLine) (entry : FaceEntry) : FaceEntry :=
  match line with
  | some line => {entry with characteristics := entry.characteristics.withTypeLine line}
  | none => {entry with fieldGaps := .field "type_line" entry.typeLine :: entry.fieldGaps}

structure Entry where
  id : String
  oracleId : Option String
  name : String
  layout : String
  faces : List FaceEntry
  gaps : List Gap := []
  deriving DecidableEq, Repr

def Entry.playableFace? (entry : Entry) : Option (Face Cards.Text) := do
  guard (entry.layout == "normal" && entry.gaps.isEmpty)
  let [face] := entry.faces | none
  guard face.fieldGaps.isEmpty
  let abilities ← face.abilities.mapM AbilitySlot.translated?
  return {face.characteristics with abilities}

end Qedh.Oracle
