import Examples.Edge

/-! Conformance vectors for `Examples.Edge`: Lean's own results on edge-case
inputs, as JSON (§3.5: every integer a decimal string, tuples as arrays).
Each case is `{"fn", "args", "result"}`. -/

open Lean Examples.Edge

def n (k : Nat) : Json := .str (toString k)
def i (k : Int) : Json := .str (toString k)
def u (k : UInt64) : Json := n k.toNat
def b (x : Bool) : Json := .bool x
def arr (xs : List Json) : Json := .arr xs.toArray
def case (fn : String) (args : List Json) (result : Json) : Json :=
  Json.mkObj [("fn", .str fn), ("args", arr args), ("result", result)]

def big : UInt64 := 0xFFFF_FFFF_FFFF_FFF0  -- above 2^63
def half : UInt64 := 0x8000_0000_0000_0000

def main : IO Unit := do
  let mut cs : Array Json := #[]
  for (x, y) in [(big, 3), (3, big), (big, half), (half, big), (big, 0), (7, 0), (half, half)] do
    let (lt, le, q, r, t) := u64Ops x y
    cs := cs.push (case "u64Ops" [u x, u y] (arr [b lt, b le, u q, u r, n t]))
  for (x, k) in [(big, 4), (1, 63), (1, 64), (1, 65), (half, 200), (big, 0)] do
    let (l, r) := u64Shift x k
    cs := cs.push (case "u64Shift" [u x, u k] (arr [u l, u r]))
  for (x, k) in [((0xFFFF_FFFF : UInt32), 4), (1, 31), (1, 32), (1, 33), (0x8000_0000, 40)] do
    let (l, r) := u32Shift x k
    cs := cs.push (case "u32Shift" [n x.toNat, n k.toNat] (arr [n l.toNat, n r.toNat]))
  for x in [(0 : UInt8), 1, 0x7F, 0xFF] do
    cs := cs.push (case "u8Not" [n x.toNat] (n (u8Not x).toNat))
  for k in [0, 2^63, 2^64 - 1, 2^64, 2^64 + 5, 2^70 + 3] do
    cs := cs.push (case "u64OfNat" [n k] (u (u64OfNat k)))
  for (x, y) in [(big, 32), (0, 1), (half, half), (big, big)] do
    let (s, d, p) := u64Arith x y
    cs := cs.push (case "u64Arith" [u x, u y] (arr [u s, u d, u p]))
  let xs : List UInt64 := [1000, big, 5, half]
  let ys : List UInt64 := [1000, big, 6, half]
  cs := cs.push (case "u64PairsEq" [arr (xs.map u), arr (ys.map u)] (arr ((u64PairsEq xs ys).map b)))
  for (x, y) in [(3, 5), (5, 3), (7, 0), (0, 0), (2^70, 3)] do
    let (s, d, m) := natOps x y
    cs := cs.push (case "natOps" [n x, n y] (arr [n s, n d, n m]))
  for (x, k) in [(1, 100), (2^100, 99), (5, 0), (12345, 3)] do
    let (r, l) := natShifts x k
    cs := cs.push (case "natShifts" [n x, n k] (arr [n r, n l]))
  for (x, y) in [((7 : Int), (2 : Int)), (-7, 2), (7, -2), (-7, -2), (-6, 3), (5, 0), (-5, 0), (-1, 36893488147419103232)] do
    let (q, r, t, a) := intOps x y
    cs := cs.push (case "intOps" [i x, i y] (arr [i q, i r, n t, n a]))
  for s in ["", "abc", "é", "👍é", "a𝄞b"] do
    cs := cs.push (case "strLen" [.str s] (n (strLen s)))
  for (c, name) in [(Color.red, "red"), (.green, "green"), (.blue, "blue")] do
    cs := cs.push (case "pick" [.str name, n 5] (n (pick c 5)))
  for k in [0, 1, 2, 5] do
    let (x, y) := swapLoop k 10 20
    cs := cs.push (case "swapLoop" [n k, n 10, n 20] (arr [n x, n y]))
  for xs in [[], [1, 2, 3], [5, 0, 7]] do
    cs := cs.push (case "captureLoop" [arr (xs.map n)] (n (captureLoop xs)))
    cs := cs.push (case "closures" [arr (xs.map n)] (arr ((closures xs).map n)))
    cs := cs.push (case "selfRefs" [arr (xs.map n)] (arr ((selfRefs xs).map n)))
  IO.println (Json.arr cs).pretty
