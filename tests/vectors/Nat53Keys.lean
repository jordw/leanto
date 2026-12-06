import Fixtures.Nat53Keys

/-! Lean's results of `Fixtures.Nat53Keys.summary` (maps and sets keyed by
`Nat53` and `Int53`), and the JSON of a one-id `Store` (one entry, so the
order of a map's entries does not matter), which each language's
`nat53keys` test compares with the generated code's. -/

open Lean Leanto Fixtures.Nat53Keys

deriving instance EncodeJson for Store

def main : IO Unit := do
  let cs := cases.map fun (s, k) =>
    Json.mkObj [("s", .str s), ("k", .str (toString k)), ("result", .str (summary s (Nat53.ofNat k)))]
  let one := ["7", "0", "9007199254740991"].map fun s =>
    Json.mkObj [("s", .str s), ("json", .str (encodeJson (build s)))]
  IO.println (Json.mkObj [("cases", .arr cs.toArray), ("stores", .arr one.toArray)]).pretty
