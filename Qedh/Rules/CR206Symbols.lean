namespace Qedh

inductive PrintRarity | common | basicLand | uncommon | rare | mythicRare | special
  deriving DecidableEq, Repr

inductive SymbolInk | black | white | silver | gold | redOrange | purple
  deriving DecidableEq, Repr

/-- CR 206.2. Identify the convention of the printing independently of its rarity. -/
inductive SymbolConvention
  | modern (whiteCommon : Bool := false)
  | beforeExodus
  | coreBeforeSixth (simplifiedChineseFifth : Bool := false)
  deriving DecidableEq, Repr

structure SetPrinting where
  setCode : String
  rarity : PrintRarity
  convention : SymbolConvention := .modern
  deriving DecidableEq, Repr

def SetPrinting.symbol? (p : SetPrinting) : Option (String × SymbolInk) := do
  let ink ← match p.convention with
    | .coreBeforeSixth false => none
    | .coreBeforeSixth true | .beforeExodus => some .black
    | .modern white => some (match p.rarity with
      | .common | .basicLand => if white then .white else .black
      | .uncommon => .silver | .rare => .gold | .mythicRare => .redOrange | .special => .purple)
  return (p.setCode, ink)

end Qedh
