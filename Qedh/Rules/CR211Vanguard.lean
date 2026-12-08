import Qedh.Rules.CR209Characteristics

namespace Qedh

/-- CR 211–212. The two signed numbers belong to the owner, independently of any abilities. -/
structure VanguardModifiers where
  hand : Int
  life : Int
  deriving DecidableEq, Repr

def Face.vanguardModifiers? (f : Face α) : Option VanguardModifiers := do
  guard (f.types.contains .vanguard)
  return ⟨← f.handModifier, ← f.lifeModifier⟩

def VanguardModifiers.startingLife (m : VanguardModifiers) : Int := 20 + m.life

def VanguardModifiers.handLimit (m : VanguardModifiers) : Int := 7 + m.hand

def VanguardModifiers.handSize (m : VanguardModifiers) := m.handLimit.toNat

def CardPrinting.handModifierFields (p : CardPrinting α) := p.textAt .handModifier .lowerLeft

def CardPrinting.lifeModifierFields (p : CardPrinting α) := p.textAt .lifeModifier .lowerRight

end Qedh
