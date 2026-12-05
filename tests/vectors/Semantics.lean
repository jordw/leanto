import Fixtures.Semantics

/-! Conformance vectors for `Fixtures.Semantics` (docs/design.md §3.4): Lean's
own results on edge-case inputs. JSON as in §3.5: every integer a decimal
string; a tuple (right-nested `Prod`) a flat array; an enum its constructor
name. Each case is `{"fn", "args", "result"}`, one per line so diffs stay
readable. Operands cross the 64-bit boundaries where a runtime's fast path
switches to big integers. Every language's test suite replays this file. -/

open Lean Fixtures.Semantics

def n (k : Nat) : Json := .str (toString k)
def i (k : Int) : Json := .str (toString k)
def tup (xs : List Json) : Json := .arr xs.toArray
def case (fn : String) (args : List Json) (result : Json) : Json :=
  Json.mkObj [("fn", .str fn), ("args", .arr args.toArray), ("result", result)]

def dedup [BEq α] (xs : List α) : List α := xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def nats : List Nat := dedup
  [0, 1, 2, 3, 5, 7, 10, 17, 256, 12345, 2 ^ 32 - 1, 2 ^ 63, 2 ^ 64 - 2, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1,
   2 ^ 64 + 5, 2 ^ 65 + 3, 2 ^ 70, 2 ^ 70 + 3, 2 ^ 100, 2 ^ 128 - 1, 2 ^ 128 + 7, 3 ^ 50, 10 ^ 30]

def ints : List Int := dedup
  [0, 1, -1, 2, -2, 3, -3, 5, -5, 6, -6, 7, -7, 10, -10, 36, 2 ^ 62, 2 ^ 63 - 1, -(2 ^ 63), -(2 ^ 63) + 1,
   2 ^ 63, -(2 ^ 63) - 1, 2 ^ 64, 2 ^ 64 + 5, -(2 ^ 64) - 5, 2 ^ 65, -(3 ^ 45), 10 ^ 30, -(10 ^ 30) - 7]

def natShiftAmounts : List Nat := [0, 1, 3, 31, 63, 64, 65, 99, 100, 130]

/-- Operands of `UInt<bits>`, as `Nat`s below `2^bits`. -/
def uvals (bits : Nat) : List Nat := dedup (([0, 1, 2, 3, 5, 7, 9, 77, 128, 200, 255, 2 ^ (bits - 1),
  2 ^ bits - 2, 2 ^ bits - 1] ++ (match bits with
  | 32 => [2 ^ 31, 0x12345678, 0xFFFF_FFFF]
  | 64 => [2 ^ 32, 6364136223846793005, 0xFFFF_FFFF_FFFF_FFF0, 0x8000_0000_0000_0000, 1000]
  | _ => [])).map (· % 2 ^ bits))

/-- Shift amounts: below, at and beyond the width. -/
def shifts (bits : Nat) : List Nat := dedup [0, 1, 3, 4, 31, 32, 33, 40, 63, 64, 65, 130, 200, 255,
  bits - 1, bits, bits + 1, 2 * bits + 3]

def strings : List String := ["", "a", "abc", "é", "e\u0301", "👍é", "🇫🇷", "日本語",
  "a\u0000b", "𝔸𝔹", "𝄞x", "a𝄞b"]

def chars : List Char := ['a', 'A', 'z', 'Z', '0', '9', ' ', '\n', '\t', '?', 'é', '\u0301', 'ß',
  '\uD7FF', '\uE000', '\uFFFF', '𐀀', '𝄞', '👍', Char.ofNat 0x10FFFF, '\u0000']

def ch (c : Char) : Json := .str (String.singleton c)

def charNats : List Nat := [0, 48, 65, 97, 233, 0xD7FF, 0xD800, 0xDBFF, 0xDC00, 0xDFFF, 0xE000, 0xFFFF,
  0x10000, 0x1D11E, 0x10FFFF, 0x110000, 2 ^ 32 + 65, 2 ^ 64 + 65]

def splitStrings : List String := ["", " ", "a", "a b  c ", " lead", "ababacabac", "aab", "abab", "aaa",
  "é\u0301é", "x𝄞y𝄞", "𝄞𝄞", "日本語", "ab"]

def seps : List String := ["", " ", "a", "ab", "aba", "aa", "b", "é", "\u0301", "𝄞", "abc", "ababacabac"]

def cases : List Json := Id.run do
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
    for k in [0, 1, 2, 3, 7, 64, 65] do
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
  for a in uvals 8 do
    let x := a.toUInt8
    let (nt, tn) := u8Unary x
    out := out.push (case "u8Unary" [n a] (tup [n nt.toNat, n tn]))
    for b in uvals 8 do
      let y := b.toUInt8
      let (s, d, p, q, r) := u8Arith x y
      out := out.push (case "u8Arith" [n a, n b] (tup [n s.toNat, n d.toNat, n p.toNat, n q.toNat, n r.toNat]))
      let (c, o, e, l, h) := u8Bits x y
      out := out.push (case "u8Bits" [n a, n b] (tup [n c.toNat, n o.toNat, n e.toNat, n l.toNat, n h.toNat]))
      let (lt, le) := u8Cmp x y
      out := out.push (case "u8Cmp" [n a, n b] (tup [.bool lt, .bool le]))
    for k in shifts 8 do
      let (c, o, e, l, h) := u8Bits x k.toUInt8
      out := out.push (case "u8Bits" [n a, n k.toUInt8.toNat] (tup [n c.toNat, n o.toNat, n e.toNat, n l.toNat, n h.toNat]))
  for k in nats do
    out := out.push (case "u8OfNat" [n k] (n (u8OfNat k).toNat))
  for a in uvals 16 do
    let x := a.toUInt16
    let (nt, tn) := u16Unary x
    out := out.push (case "u16Unary" [n a] (tup [n nt.toNat, n tn]))
    for b in uvals 16 do
      let y := b.toUInt16
      let (s, d, p, q, r) := u16Arith x y
      out := out.push (case "u16Arith" [n a, n b] (tup [n s.toNat, n d.toNat, n p.toNat, n q.toNat, n r.toNat]))
      let (c, o, e, l, h) := u16Bits x y
      out := out.push (case "u16Bits" [n a, n b] (tup [n c.toNat, n o.toNat, n e.toNat, n l.toNat, n h.toNat]))
      let (lt, le) := u16Cmp x y
      out := out.push (case "u16Cmp" [n a, n b] (tup [.bool lt, .bool le]))
    for k in shifts 16 do
      let (c, o, e, l, h) := u16Bits x k.toUInt16
      out := out.push (case "u16Bits" [n a, n k.toUInt16.toNat] (tup [n c.toNat, n o.toNat, n e.toNat, n l.toNat, n h.toNat]))
  for k in nats do
    out := out.push (case "u16OfNat" [n k] (n (u16OfNat k).toNat))
  for a in uvals 32 do
    let x := a.toUInt32
    let (nt, tn) := u32Unary x
    out := out.push (case "u32Unary" [n a] (tup [n nt.toNat, n tn]))
    for b in uvals 32 do
      let y := b.toUInt32
      let (s, d, p, q, r) := u32Arith x y
      out := out.push (case "u32Arith" [n a, n b] (tup [n s.toNat, n d.toNat, n p.toNat, n q.toNat, n r.toNat]))
      let (c, o, e, l, h) := u32Bits x y
      out := out.push (case "u32Bits" [n a, n b] (tup [n c.toNat, n o.toNat, n e.toNat, n l.toNat, n h.toNat]))
      let (lt, le) := u32Cmp x y
      out := out.push (case "u32Cmp" [n a, n b] (tup [.bool lt, .bool le]))
    for k in shifts 32 do
      let (c, o, e, l, h) := u32Bits x k.toUInt32
      out := out.push (case "u32Bits" [n a, n k.toUInt32.toNat] (tup [n c.toNat, n o.toNat, n e.toNat, n l.toNat, n h.toNat]))
  for k in nats do
    out := out.push (case "u32OfNat" [n k] (n (u32OfNat k).toNat))
  for a in uvals 64 do
    let x := a.toUInt64
    let (nt, tn) := u64Unary x
    out := out.push (case "u64Unary" [n a] (tup [n nt.toNat, n tn]))
    for b in uvals 64 do
      let y := b.toUInt64
      let (s, d, p, q, r) := u64Arith x y
      out := out.push (case "u64Arith" [n a, n b] (tup [n s.toNat, n d.toNat, n p.toNat, n q.toNat, n r.toNat]))
      let (c, o, e, l, h) := u64Bits x y
      out := out.push (case "u64Bits" [n a, n b] (tup [n c.toNat, n o.toNat, n e.toNat, n l.toNat, n h.toNat]))
      let (lt, le) := u64Cmp x y
      out := out.push (case "u64Cmp" [n a, n b] (tup [.bool lt, .bool le]))
    for k in shifts 64 do
      let (c, o, e, l, h) := u64Bits x k.toUInt64
      out := out.push (case "u64Bits" [n a, n k.toUInt64.toNat] (tup [n c.toNat, n o.toNat, n e.toNat, n l.toNat, n h.toNat]))
  for k in nats do
    out := out.push (case "u64OfNat" [n k] (n (u64OfNat k).toNat))
  let big : UInt64 := 0xFFFF_FFFF_FFFF_FFF0
  let half : UInt64 := 0x8000_0000_0000_0000
  for (xs, ys) in [([1000, big, 5, half], [1000, big, 6, half]), ([], []), ([half], [half, 1])] do
    out := out.push (case "u64PairsEq" [tup (xs.map (n ·.toNat)), tup (ys.map (n ·.toNat))]
      (tup ((u64PairsEq xs ys).map .bool)))
  for s in strings do
    out := out.push (case "strLen" [.str s] (n (strLen s)))
    out := out.push (case "strChars" [.str s] (tup ((strChars s).map ch)))
    out := out.push (case "strOfChars" [tup ((s.toList).map ch)] (.str (strOfChars s.toList)))
    out := out.push (case "strUpper" [.str s] (.str (strUpper s)))
    for c in ['a', 'é', '𝄞', '\u0000'] do
      let (p, q) := strPush s c
      out := out.push (case "strPush" [.str s, ch c] (tup [.str p, .str q]))
      let (m, e, r) := charsOps s c
      out := out.push (case "charsOps" [.str s, ch c] (tup [.bool m, .bool e, tup (r.map ch)]))
  for s in ["abba", "abcba", "aé𝄞éa"] do
    let (m, e, r) := charsOps s 'b'
    out := out.push (case "charsOps" [.str s, ch 'b'] (tup [.bool m, .bool e, tup (r.map ch)]))
  for c in chars do
    out := out.push (case "charCode" [ch c] (n (charCode c)))
    let (d, lt, ge) := charVsLits c
    out := out.push (case "charVsLits" [ch c] (tup [.bool d, .bool lt, .bool ge]))
    let (a, b, c', d', e, f) := charClass c
    out := out.push (case "charClass" [ch c] (tup [.bool a, .bool b, .bool c', .bool d', .bool e, .bool f]))
    let (u, l, v) := charCase c
    out := out.push (case "charCase" [ch c] (tup [ch u, ch l, n v]))
    for d in chars do
      let (lt, le, eq) := charCmp c d
      out := out.push (case "charCmp" [ch c, ch d] (tup [.bool lt, .bool le, .bool eq]))
  for k in charNats do
    out := out.push (case "charOfNat" [n k] (ch (charOfNat k)))
  for xs in [[], [7], [1, 2, 3]] do
    for k in [0, 1, 2, 5] do
      let (x, h, l) := bangs xs k
      out := out.push (case "bangs" [tup (xs.map n), n k] (tup [n x, n h, n l]))
    out := out.push (case "panicTail" [tup (xs.map n)] (tup ((panicTail xs).map n)))
  for k in [0, 1, 3] do
    out := out.push (case "arrBang" [tup (["a", "b"].map .str), n k] (.str (arrBang #["a", "b"] k)))
    out := out.push (case "panicStr" [n k] (.str (panicStr k)))
  -- past CPython's default 4300-digit int <-> str limit (audit/py F1)
  for k in [2 ^ 20000, 10 ^ 4300, 10 ^ 4300 - 1] do
    out := out.push (case "panicStr" [n k] (.str (panicStr k)))
  out := out.push (case "optBang" [.null] (i (optBang none)))
  out := out.push (case "optBang" [i (-4)] (i (optBang (some (-4)))))
  for s in ["", "xy", "𝄞"] do
    out := out.push (case "panicChar" [.str s] (ch (panicChar s)))
  for (xs, ys) in [([], []), ([1, 2, 2, -3], [2]), ([5, 5], [5, 7]), ([0, 2 ^ 70, -(2 ^ 70)], [1])] do
    let (sz, e, cs) := setOps xs ys
    out := out.push (case "setOps" [tup (xs.map i), tup (ys.map i)] (tup [n sz, .bool e, tup (cs.map .bool)]))
  let setInputs : List (List Int × List Int) := [([], []), ([1], []), ([], [2]), ([1, 2, 3], [2, 3, 4]),
    ([2, 4], [2, 4]), ([4, 2, 2], [2, 4]), ([-1, 0, 5], [7, 9]), ([6, 8, -2], [8]),
    ([2 ^ 70, -(2 ^ 70), 2 ^ 64], [2 ^ 64, 3]), ([1, 1, 1], [1])]
  for (xs, ys) in setInputs do
    let (obs, al, an, eq, comm, dEmpty) := setAlgebra xs ys
    let o (p : Nat × List Bool) : Json := tup [n p.1, tup (p.2.map .bool)]
    out := out.push (case "setAlgebra" [tup (xs.map i), tup (ys.map i)]
      (tup [tup (obs.map o), .bool al, .bool an, .bool eq, .bool comm, .bool dEmpty]))
  let mapInputs : List (List (Int × Nat) × List (Int × Nat)) := [([], []), ([(1, 1)], []),
    ([], [(2, 9)]), ([(1, 10), (2, 20)], [(2, 21), (3, 30)]), ([(1, 1), (1, 2), (4, 0)], [(1, 3), (1, 4)]),
    ([(-2, 6), (3, 1)], [(-2, 6)]), ([(2 ^ 70, 2 ^ 70), (5, 7)], [(2 ^ 70, 1), (6, 2 ^ 64)])]
  for (xs, ys) in mapInputs do
    let (obs, al, an) := mapAlgebra xs ys
    let pr (p : Int × Nat) : Json := tup [i p.1, n p.2]
    let o (p : Nat × List (Option Nat)) : Json :=
      tup [n p.1, tup (p.2.map fun | some v => n v | none => .null)]
    out := out.push (case "mapAlgebra" [tup (xs.map pr), tup (ys.map pr)]
      (tup [tup (obs.map o), .bool al, .bool an]))
  let keyInputs : List (List (Int × Nat) × List (String × Nat)) := [([], []),
    ([(1, 2), (1, 2), (-1, 2), (1, 3)], [("a", 1), ("a", 1), ("b", 2), ("a", 2), ("", 0)]),
    ([(2 ^ 70, 2 ^ 70), (2 ^ 70, 2 ^ 70)], [("a", 1)]), ([(0, 0)], [("é", 2 ^ 64), ("b", 2)])]
  for (ps, qs) in keyInputs do
    let (cs, np, nu, gs, eq, nf) := valueKeys ps qs
    let pr (p : Int × Nat) : Json := tup [i p.1, n p.2]
    let ps' (p : String × Nat) : Json := tup [.str p.1, n p.2]
    out := out.push (case "valueKeys" [tup (ps.map pr), tup (qs.map ps')]
      (tup [tup (cs.map .bool), n np, n nu, tup (gs.map n), .bool eq, n nf]))
  for (xs, ps) in [([], []), ([1, 2, 2, 5], [("a", 1), ("b", 2), ("a", 3)]), ([-4, 4], [("", 0)]),
      ([2 ^ 70, 3], [("b", 5), ("c", 2), ("d", 1)])] do
    let (len, an, al, ds, nb, nk, hb) := orderFree xs ps
    out := out.push (case "orderFree" [tup (xs.map i), tup (ps.map fun (k, v) => tup [.str k, n v])]
      (tup [n len, .bool an, .bool al, tup (ds.map .bool), n nb, n nk, .bool hb]))
  for s in strings do
    let (k, a) := distinctChars s
    out := out.push (case "distinctChars" [.str s] (tup [n k, .bool a]))
  for xs in [[], [7], [1, 2, 3], [5, 3, 10, 1]] do
    let (r, d) := foldrOps xs
    out := out.push (case "foldrOps" [tup (xs.map n)] (tup [tup (r.map n), n d]))
  for xs in [[], [-3], [4, -1, 2 ^ 70]] do
    let (m, z, z5, sq) := idxOps xs.toArray
    let pr (p : Int × Nat) : Json := tup [i p.1, n p.2]
    out := out.push (case "idxOps" [tup (xs.map i)]
      (tup [tup (m.toList.map i), tup (z.map pr), tup (z5.toList.map pr), tup (sq.map n)]))
  for s in splitStrings do
    for sep in seps do
      out := out.push (case "strSplitOn" [.str s, .str sep] (tup ((strSplitOn s sep).map .str)))
  for (c, name) in [(Color.red, "red"), (.green, "green"), (.blue, "blue")] do
    for k in [0, 5, 2 ^ 64] do
      out := out.push (case "pick" [.str name, n k] (n (pick c k)))
  for k in [0, 1, 2, 5, 100] do
    let (x, y) := swapLoop k 10 20
    out := out.push (case "swapLoop" [n k, n 10, n 20] (tup [n x, n y]))
  for xs in [[], [1, 2, 3], [5, 0, 7], [1, 5, 3], [2 ^ 64, 1]] do
    out := out.push (case "captureLoop" [tup (xs.map n)] (n (captureLoop xs)))
    out := out.push (case "closures" [tup (xs.map n)] (tup ((closures xs).map n)))
    out := out.push (case "selfRefs" [tup (xs.map n)] (tup ((selfRefs xs).map n)))
    for y in [0, 4, 10] do
      out := out.push (case "adders" [tup (xs.map n), n y] (tup ((adders xs y).map n)))
      out := out.push (case "pickers" [tup (xs.map n), n y] (tup ((pickers xs y).map n)))
  return out.toList

def main : IO Unit :=
  IO.println ("[\n" ++ ",\n".intercalate (cases.map (·.compress)) ++ "\n]")
