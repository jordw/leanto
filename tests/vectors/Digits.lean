import Lean.Data.Json

/-! Long decimal digit strings (audit R10): runtimes may parse a long `Nat`
or `Int` by halves (runtime/rs/rt.rs `parse_decimal`), so each case is a
number whose length is near the boundaries of that split, with Lean's own
remainders of it modulo a prime and modulo 2^64, which a test computes again
from the parsed value. One case per line. -/

open Lean

def nats : List Nat :=
  [10 ^ 1000, 10 ^ 1000 - 1, 10 ^ 1001 + 7, 7 ^ 1183, 7 ^ 2367, 3 ^ 4200, 10 ^ 4000 - 1, 2 ^ 30000 + 1,
   7 ^ 12000]

def p : Nat := 1000000007

def case (x : Int) : Json :=
  Json.mkObj [("digits", .str (toString x)), ("modP", .str (toString (x % p))),
    ("mod64", .str (toString (x % 2 ^ 64)))]

def main : IO Unit := do
  let mut out : Array String := #[]
  for n in nats do
    out := out.push (case (Int.ofNat n)).compress
    out := out.push (case (-Int.ofNat n)).compress
  IO.println ("[\n" ++ ",\n".intercalate out.toList ++ "\n]")
