import Qedh.Rules.CR201Names
import Qedh.Rules.CR206PrintingVocabulary

namespace Qedh

/-- CR 206.1. An explicitly recorded location overrides the usual one. -/
def CardPrinting.symbolLocation? (p : CardPrinting α) : Option PrintLocation :=
  (p.fields.find? (·.part == .expansionSymbol)).map PrintedField.location <|>
    p.expansionSymbol?.map (fun _ => .belowRightOfIllustration)

theorem CardPrinting.changeExpansion_card (p : CardPrinting α) (e : Option SetPrinting) (who : Player) (z : Place) :
    ({p with expansion := e}).card who z = p.card who z := rfl

/-- CR 206.3. First appearances are separate from lists of all the cards printed in a set. -/
inductive OriginalExpansion | arabianNights | antiquities | homelands
  deriving DecidableEq, Repr

def OriginalExpansion.names : OriginalExpansion → List String
  | .arabianNights => PrintingVocabulary.arabianNights
  | .antiquities => PrintingVocabulary.antiquities
  | .homelands => PrintingVocabulary.homelands

def ObjectFilter.originallyPrintedIn (set : OriginalExpansion) : ObjectFilter := .nameIn set.names

theorem OriginalExpansion.matches_iff (set : OriginalExpansion) (b : Board α) (o : Object α) :
    (ObjectFilter.originallyPrintedIn set).matches b o = true ↔
      ∃ n ∈ o.values.face.rulesNames, ∃ s ∈ set.names, EnglishName.canonicalSpelling s = EnglishName.canonicalSpelling n := by
  simp [ObjectFilter.originallyPrintedIn, ObjectFilter.matches, Face.hasListedName]

structure SetChecklist where
  code : String
  /-- Canonical English names of the registered faces, including reprints. -/
  cards : List String
  deriving DecidableEq, Repr

/-- CR 206.4. The format authority supplies the allowed checklists, individual
exceptions and bans for the event. An object registers under its Oracle identity. -/
structure ConstructedCardPool where
  allowedSets : List SetChecklist
  additional : List String := []
  banned : List String := []
  deriving DecidableEq, Repr

def ConstructedCardPool.admits (pool : ConstructedCardPool) (f : Face α) : Bool :=
  let inList := fun (names : List String) => names.any fun n =>
    EnglishName.canonicalSpelling n == EnglishName.canonicalSpelling f.rulesName
  !f.rulesName.isEmpty && !inList pool.banned &&
    (inList pool.additional || pool.allowedSets.any (fun s => inList s.cards))

theorem ConstructedCardPool.printing_independent (pool : ConstructedCardPool) (p q : CardPrinting α)
    (h : p.oracle.rulesName = q.oracle.rulesName) :
    pool.admits p.oracle = pool.admits q.oracle := by simp [admits,h]

end Qedh
