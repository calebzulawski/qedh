import Qedh.Cards
import Std.Data.HashMap

namespace Qedh.Cards.Library

def entries := Oracle.Builtin.entries

private def facesByName : Std.HashMap String (Face Cards.Text) :=
  Oracle.Builtin.faces.foldl (fun index face => index.insert face.name face) {}

private def playableByName : Std.HashMap String (Face Cards.Text) :=
  entries.foldl (fun index entry => match entry.playableFace? with
    | some face => index.insertIfNew entry.name face
    | none => index) {}

private def entriesByOracleId : Std.HashMap String Oracle.Entry :=
  entries.foldl (fun index entry => match entry.oracleId with
    | some id => index.insert id entry
    | none => index) {}

def entryByOracleId? (id : String) : Option Oracle.Entry :=
  entriesByOracleId[id]?

/-- The generated draft is available for inspection and for proofs scoped to
a modeled mechanic. Use `playableFace?` when starting ordinary play. -/
def draftFace? (name : String) : Option (Face Cards.Text) :=
  facesByName[name]?

def playableFace? (name : String) : Option (Face Cards.Text) :=
  playableByName[name]?

abbrev book := Cards.book

end Qedh.Cards.Library
