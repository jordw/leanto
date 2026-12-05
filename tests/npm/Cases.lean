import Leanto.Json
import Examples.Cart
import Examples.Semver

/-! Inputs and Lean's results for tests/npm (run.sh): `main.ts` decodes the
inputs with the codecs of two separately generated trees (Examples.Cart and
Examples.Semver, each `leanto gen --ts-runtime package`), calls the
generated functions, and checks every result against Lean's. -/

open Lean Leanto

deriving instance EncodeJson for Examples.Cart.Tier, Examples.Cart.LineItem
deriving instance EncodeJson for Examples.Semver.Ident, Examples.Semver.Version

def items : List Examples.Cart.LineItem :=
  [{ sku := "a", unitCents := 250, qty := 3 },
   { sku := "b", unitCents := 2 ^ 64, qty := 2 },
   { sku := "é😀", unitCents := 0, qty := 7 }]

def versions : List String :=
  ["1.2.3", "1.2.3-alpha.1", "2.0.0+build.5", "0.0.1-rc.1", "1.10.0"]

def ranges : List String :=
  ["^1.2.0", ">=1.2.3 <2.0.0", "~0.0.1", "<1.0.0 || >=2.0.0", "1.2.3"]

def main : IO Unit := do
  let cart := Json.mkObj [
    ("items", .str (encodeJson items)),
    ("subtotal", .str (toString (Examples.Cart.subtotal items)))]
  let vs := versions.filterMap Examples.Semver.Version.parse
  let semver := vs.map fun v => Json.mkObj [
    ("json", .str (encodeJson v)),
    ("text", .str v.toString),
    ("satisfies", .arr (ranges.map fun r => Json.arr #[.str r, .bool (Examples.Semver.satisfies r v)]).toArray)]
  IO.println (Json.mkObj [("cart", cart), ("semver", .arr semver.toArray)]).compress
