import Qedh.Rules.CR206Symbols

namespace Qedh

structure PrintingId where
  setCode : String
  collectorNumber : String
  deriving DecidableEq, Repr

/-- Keep the face's own spelling, including leading zeroes and letter suffixes.
Nothing requires the collector number to lie within the displayed set total. -/
structure CollectorInscription where
  number : String
  total : Option String := none
  nonempty : number.isEmpty = false := by decide
  numericTotal : total.all (fun t => !t.isEmpty && t.toList.all Char.isDigit) = true := by decide
  deriving DecidableEq, Repr

def CollectorInscription.text (c : CollectorInscription) : String :=
  c.number ++ ((c.total.map ("/" ++ ·)).getD "")

structure RarityLetter where
  letter : Char
  alphabetic : letter.isAlpha = true := by decide
  deriving DecidableEq, Repr

structure PrintingCodes where
  setCode : String
  language : String
  premium : Bool := false
  three : setCode.length = 3 := by decide
  two : language.length = 2 := by decide
  deriving DecidableEq, Repr

def PrintingCodes.text (c : PrintingCodes) : String :=
  c.setCode ++ (if c.premium then " ★ " else " • ") ++ c.language

inductive CreditMark | paintbrush | abbreviation
  deriving DecidableEq, Repr

inductive LegalPosition | bottom | bottomRight
  deriving DecidableEq, Repr

inductive FooterInscription
  | collector (id : CollectorInscription) | rarity (mark : RarityLetter)
  | promotion (label : String) | version (printing : PrintingId)
  | codes (pair : PrintingCodes) | artist (mark : CreditMark) (name : String)
  | legal (position : LegalPosition) (trademark copyright : String)
  deriving DecidableEq, Repr

structure PrintingFooter where
  collector : Option CollectorInscription := none
  rarity : Option RarityLetter := none
  promotion : Option String := none
  codes : Option PrintingCodes := none
  credit : Option (CreditMark × String) := none
  legal : Option (LegalPosition × String × String) := none
  deriving DecidableEq, Repr

/-- CR 213.1. Each item is optional. Use the same original-printing identifier as CR 201.3c. -/
def PrintingFooter.inscriptions (footer : PrintingFooter) (version : Option PrintingId := none) :
    List FooterInscription :=
  [footer.collector.map .collector, footer.rarity.map .rarity, footer.promotion.map .promotion,
   version.map .version, footer.codes.map .codes, footer.credit.map fun (mark,name) => .artist mark name,
   footer.legal.map fun (position,tm,rights) => .legal position tm rights].reduceOption

end Qedh
