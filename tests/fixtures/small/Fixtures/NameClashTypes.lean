import Leanto
/-! Two types `BarBaz` and `Bar_Baz`: Lean names differ, but per-language
type spellings collide in every printer that normalises separators/case.
Regression fixture: generation must be refused (see `fixtures.sh`). -/
namespace Small.Fixtures.NameClashTypes
open Leanto (EncodeJson DecodeJson)

structure BarBaz where
  total : Nat
  deriving Repr, BEq, EncodeJson, DecodeJson

structure Bar_Baz where
  total : Nat
  deriving Repr, BEq, EncodeJson, DecodeJson

@[leanto] def sumBarBaz (b : BarBaz) : Nat := b.total

@[leanto] def sumBazBar (b : Bar_Baz) : Nat := b.total + 3000

end Small.Fixtures.NameClashTypes
