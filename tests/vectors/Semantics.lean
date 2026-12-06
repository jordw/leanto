import Fixtures.Replay.Semantics

/-! `Nat` and `Int` vectors for the runtimes' own tests: Lean's results on the
operands of `Fixtures.Replay.Semantics`, which cross the 64-bit boundaries
where a runtime's fast path switches to big integers, with the arguments
spelled out so a test can call its runtime directly (tests/go/bignat_test.go;
tests/py/codec_test.py reads the `panicStr` texts past CPython's 4300-digit
limit). JSON as in docs/design.md §3.5: every integer a decimal string, a
tuple (right-nested `Prod`) a flat array. Each case is `{"fn", "args",
"result"}`, one per line. Every language checks the semantics themselves by
replaying `Fixtures.Replay.Semantics` (tests/vectors/Replay.lean). -/

open Lean Fixtures.Semantics Fixtures.Replay.Semantics

def n (k : Nat) : Json := .str (toString k)
def i (k : Int) : Json := .str (toString k)
def tup (xs : List Json) : Json := .arr xs.toArray
def case (fn : String) (args : List Json) (result : Json) : Json :=
  Json.mkObj [("fn", .str fn), ("args", .arr args.toArray), ("result", result)]

def vectors : List Json := Id.run do
  let mut out : Array Json := #[]
  for a in nats do
    for b in nats do
      let (s, d, p, q, r) := natArith a b
      out := out.push (case "natArith" [n a, n b] (tup [n s, n d, n p, n q, n r]))
      let (lt, le, mx, mn) := natCmp a b
      out := out.push (case "natCmp" [n a, n b] (tup [.bool lt, .bool le, n mx, n mn]))
    for k in natShiftAmounts do
      let (r, l) := natShifts a k
      out := out.push (case "natShifts" [n a, n k] (tup [n r, n l]))
    for b in nats do
      let (x, y, z) := natBits a b
      out := out.push (case "natBits" [n a, n b] (tup [n x, n y, n z]))
    for k in natPowers do
      let (p, q) := natPow a k
      out := out.push (case "natPow" [n a, n k] (tup [n p, n q]))
  for a in ints do
    let (ng, tn, ab) := intUnary a
    out := out.push (case "intUnary" [i a] (tup [i ng, n tn, n ab]))
    for b in ints do
      let (s, d, p, q, r) := intArith a b
      out := out.push (case "intArith" [i a, i b] (tup [i s, i d, i p, i q, i r]))
      let (lt, le) := intCmp a b
      out := out.push (case "intCmp" [i a, i b] (tup [.bool lt, .bool le]))
  for k in [0, 1, 3] ++ hugeNats do
    out := out.push (case "panicStr" [n k] (.str (panicStr k)))
  return out.toList

def main : IO Unit :=
  IO.println ("[\n" ++ ",\n".intercalate (vectors.map (·.compress)) ++ "\n]")
