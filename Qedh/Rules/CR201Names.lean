import Qedh.List
import Qedh.Rules.CR613Layers

namespace Qedh

/-- CR 201.2a. For a group, a single name must belong to *every* member. -/
def Face.haveCommonName : List (Face α) → Bool
  | [] => false
  | f :: fs => f.rulesNames.any fun n => fs.all (·.hasName n)

/-- CR 201.2c. The singled-out object needs a name. The comparison objects may be nameless. -/
def Face.differsFromEach (f : Face α) (others : List (Face α)) :=
  !f.rulesNames.isEmpty && others.all (!f.sharesName ·)

/-- CR 201.2b. Every object must be named and every pair must be disjoint. -/
def Face.haveDifferentNames : List (Face α) → Bool
  | [] => true
  | f :: fs => f.differsFromEach fs && haveDifferentNames fs

theorem Face.sharesName_iff (f g : Face α) :
    f.sharesName g = true ↔ ∃ n ∈ f.rulesNames, n ∈ g.rulesNames := by
  simp [Face.sharesName, Face.hasName]

theorem Face.commonName_cons_iff (f : Face α) (fs : List (Face α)) :
    Face.haveCommonName (f :: fs) = true ↔ ∃ n ∈ f.rulesNames, ∀ g ∈ fs, n ∈ g.rulesNames := by
  simp [Face.haveCommonName, Face.hasName]

theorem Face.differsFromEach_iff (f : Face α) (fs : List (Face α)) :
    f.differsFromEach fs = true ↔ f.rulesNames ≠ [] ∧ ∀ g ∈ fs, f.sharesName g = false := by
  simp [Face.differsFromEach]

theorem Face.haveDifferentNames_iff (fs : List (Face α)) : Face.haveDifferentNames fs = true ↔
    (∀ f ∈ fs, f.rulesNames ≠ []) ∧ fs.Pairwise (fun f g => f.sharesName g = false) := by
  induction fs with
  | nil => simp [Face.haveDifferentNames]
  | cons f fs ih =>
    simp [Face.haveDifferentNames, Face.differsFromEach_iff, ih, List.pairwise_cons]
    grind

def FaceCriterion.matchesFace (f : Face α) : FaceCriterion → Bool
  | .any => true
  | .hasType t => f.types.contains t
  | .hasSupertype t => f.supertypes.contains t
  | .hasSubtype t => f.subtypes.contains t
  | .hasColor c => f.colors.contains c
  | .manaValue v => f.manaValue == v
  | .neg a => !a.matchesFace f
  | .both a b => a.matchesFace f && b.matchesFace f
  | .either a b => a.matchesFace f || b.matchesFace f

/-- CR 201.4 and 604.3. A name restriction tests the characteristics of
the Oracle card, including its own characteristic-defining abilities. -/
def FaceCriterion.accepts (f : Face α) (test : FaceCriterion) : Bool :=
  test.matchesFace f.definedQualities

def Rulebook.oracleNameFaces (book : Rulebook α) : List (Face α) :=
  book.oracleCards ++ book.oracleCardFaces.flatMap fun c => [c.front,c.alternative]

def Face.nameChoices (f : Face α) : List CardNameChoice :=
  if f.name.isEmpty || f.rulesName.isEmpty then [] else
  ([⟨f.name,f.rulesName⟩,⟨f.rulesName,f.rulesName⟩] : List CardNameChoice).eraseDups

def Rulebook.cardNameChoices (book : Rulebook α) (test : FaceCriterion) :=
  ((book.oracleNameFaces.filter (test.accepts ·)).flatMap Face.nameChoices).eraseDups

def Rulebook.resolveName? (book : Rulebook α) (test : FaceCriterion) (spelling : String) : Option String :=
  ((book.cardNameChoices test).find? (·.spelling == spelling)).map CardNameChoice.canonical

/-- Compile a named-card reference in Oracle text to a canonical selector. -/
def Rulebook.objectNamed? (book : Rulebook α) (spelling : String) : Option ObjectFilter :=
  (book.resolveName? .any spelling).map ObjectFilter.hasName

/-- A printed reference to this object keeps that meaning when another object
gains the text. A reference bound to a particular granting source retains its
generation when the ability is copied (CR 201.5–5c). -/
inductive PrintedSelfName | full | shortened | alternateTitle
  deriving DecidableEq, Repr

def PrintedSelfName.operand (_ : PrintedSelfName) : DamageDealer slots := .source

theorem Rulebook.cardNameChoices_iff (book : Rulebook α) (test : FaceCriterion) (n : CardNameChoice) :
    n ∈ book.cardNameChoices test ↔
      ∃ f ∈ book.oracleNameFaces, test.accepts f = true ∧ n ∈ f.nameChoices := by
  simp [Rulebook.cardNameChoices, mem_eraseDups, List.mem_flatMap, and_assoc]

/-- The rules meaning of the name on any localized or alternate-art printing. -/
def CardPrinting.rulesNames (p : CardPrinting α) := p.oracle.rulesNames

theorem CardPrinting.same_oracle_names (p q : CardPrinting α) (h : p.oracle = q.oracle) :
    p.rulesNames = q.rulesNames := by simp [CardPrinting.rulesNames,h]

end Qedh
