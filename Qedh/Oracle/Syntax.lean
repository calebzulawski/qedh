import Qedh.Oracle.Catalog
import Lean.Elab.Deriving.ToExpr
import Lean.Elab.Term

namespace Qedh.Oracle
open Lean

deriving instance ToExpr for CardType
deriving instance ToExpr for Supertype
deriving instance ToExpr for SubtypeFamily
deriving instance ToExpr for Subtype
deriving instance ToExpr for TypeLine

/-- Resolve Oracle type lines at elaboration so proofs can reduce card data directly. -/
elab "oracleTypeLine% " raw:str : term => do
  let text := raw.getString
  let text := if text.startsWith "Token " then String.mk (text.toList.drop 6) else text
  return toExpr (TypeLine.parse? text)

end Qedh.Oracle
