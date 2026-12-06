import Fixtures.UIntCompare

/-! Conformance vectors for `Fixtures.UIntCompare` (tests/rs/tests/uint_compare.rs):
each function at a few inputs, as `[input, result]`. -/

open Lean Fixtures.UIntCompare

def main : IO Unit :=
  IO.println <| Json.pretty <| Json.mkObj [
    ("below16", toJson ([0, 65535].map fun (x : UInt16) => (x.toNat, below16 x))),
    ("atLeast", toJson ([0, 199, 200, 255].map fun (x : UInt8) => (x.toNat, atLeast x))),
    ("is32", toJson ([0, 4000000000].map fun (x : UInt32) => (x.toNat, is32 x))),
    ("big64", toJson ([0, 18446744073709551614, 18446744073709551615].map fun (x : UInt64) => (x.toNat, big64 x))),
    ("huge", toJson ([0, 18446744073709551615].map fun (x : UInt64) => (x.toNat, huge x)))]
