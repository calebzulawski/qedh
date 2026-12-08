import Qedh.Types

namespace Qedh

/-- Player operands in a characteristic-defining ability use the object as
their source, including in a hidden zone or outside the game. -/
inductive CharacteristicPlayer | controller | owner | chosen
  deriving DecidableEq, Repr

inductive CharacteristicDomain
  | all | controlledBy (who : CharacteristicPlayer) | ownedBy (who : CharacteristicPlayer)
  deriving DecidableEq, Repr

inductive CharacteristicMeasure | objects | distinctCardTypes
  deriving DecidableEq, Repr

/-- Numbers read by a characteristic-defining ability at layer 7a. -/
inductive CharacteristicExpr
  | constant (value : Int)
  | count (zone : ZoneKind) (domain : CharacteristicDomain) (filter : ObjectFilter)
      (measure : CharacteristicMeasure := .objects)
  | add (left right : CharacteristicExpr)
  | multiply (left right : CharacteristicExpr)
  deriving DecidableEq, Repr

/-- A definition can specify either axis, or both independently. -/
structure StatDefinition where
  power : Option CharacteristicExpr := none
  toughness : Option CharacteristicExpr := none
  deriving DecidableEq, Repr

def StatDefinition.both (e : CharacteristicExpr) : StatDefinition := ⟨some e,some e⟩

end Qedh
