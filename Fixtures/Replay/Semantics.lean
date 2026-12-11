import Fixtures.Replay
import Fixtures.Semantics

/-! Cases of `Fixtures.Semantics` (docs/design.md §3.4), replayed in every
language (`Fixtures.Replay`): Lean's own results on edge-case inputs.
Operands cross the 64-bit boundaries where a runtime's fast path switches to
big integers. The operand lists are also the inputs of
tests/vectors/Semantics.lean, the `Nat`/`Int` vectors some runtimes' own
tests read. -/

namespace Fixtures.Replay.Semantics

open Fixtures.Replay Fixtures.Semantics

@[leanto_cost_lint "test-vector dedup over short literal lists; the quadratic scan is the semantics under test"] def dedup [BEq α] (xs : List α) : List α := xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def nats : List Nat := dedup
  [0, 1, 2, 3, 5, 7, 10, 17, 256, 12345, 2 ^ 32 - 1, 2 ^ 63, 2 ^ 64 - 2, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1,
   2 ^ 64 + 5, 2 ^ 65 + 3, 2 ^ 70, 2 ^ 70 + 3, 2 ^ 100, 2 ^ 128 - 1, 2 ^ 128 + 7, 3 ^ 50, 10 ^ 30]

def ints : List Int := dedup
  [0, 1, -1, 2, -2, 3, -3, 5, -5, 6, -6, 7, -7, 10, -10, 36, 2 ^ 62, 2 ^ 63 - 1, -(2 ^ 63), -(2 ^ 63) + 1,
   2 ^ 63, -(2 ^ 63) - 1, 2 ^ 64, 2 ^ 64 + 5, -(2 ^ 64) - 5, 2 ^ 65, -(3 ^ 45), 10 ^ 30, -(10 ^ 30) - 7]

def natShiftAmounts : List Nat := [0, 1, 3, 31, 63, 64, 65, 99, 100, 130]

def natPowers : List Nat := [0, 1, 2, 3, 7, 64, 65]

/-- Operands of `UInt<bits>`, as `Nat`s below `2^bits`. -/
def uvals (bits : Nat) : List Nat := dedup (([0, 1, 2, 3, 5, 7, 9, 77, 128, 200, 255, 2 ^ (bits - 1),
  2 ^ bits - 2, 2 ^ bits - 1] ++ (match bits with
  | 32 => [2 ^ 31, 0x12345678, 0xFFFF_FFFF]
  | 64 => [2 ^ 32, 6364136223846793005, 0xFFFF_FFFF_FFFF_FFF0, 0x8000_0000_0000_0000, 1000]
  | _ => [])).map (· % 2 ^ bits))

/-- Shift amounts: below, at and beyond the width. -/
def shifts (bits : Nat) : List Nat := dedup [0, 1, 3, 4, 31, 32, 33, 40, 63, 64, 65, 130, 200, 255,
  bits - 1, bits, bits + 1, 2 * bits + 3]

/-- The shift amounts that are not also operands (those cases exist already),
as `Nat`s below `2^bits`. -/
def shiftsBeyond (bits : Nat) : List Nat :=
  dedup ((shifts bits).map (· % 2 ^ bits)) |>.filter fun k => !(uvals bits).contains k

def strings : List String := ["", "a", "abc", "é", "é", "👍é", "🇫🇷", "日本語",
  "a\u0000b", "𝔸𝔹", "𝄞x", "a𝄞b"]

def chars : List Char := ['a', 'A', 'z', 'Z', '0', '9', ' ', '\n', '\t', '?', 'é', '́', 'ß',
  '퟿', '', '￿', '𐀀', '𝄞', '👍', Char.ofNat 0x10FFFF, '\u0000']

def charNats : List Nat := [0, 48, 65, 97, 233, 0xD7FF, 0xD800, 0xDBFF, 0xDC00, 0xDFFF, 0xE000, 0xFFFF,
  0x10000, 0x1D11E, 0x10FFFF, 0x110000, 2 ^ 32 + 65, 2 ^ 64 + 65]

def splitStrings : List String := ["", " ", "a", "a b  c ", " lead", "ababacabac", "aab", "abab", "aaa",
  "é́é", "x𝄞y𝄞", "𝄞𝄞", "日本語", "ab"]

def seps : List String := ["", " ", "a", "ab", "aba", "aa", "b", "é", "́", "𝄞", "abc", "ababacabac"]

/-- The `panicStr` operands past CPython's default 4300-digit int ↔ str limit (audit/py F1). -/
def hugeNats : List Nat := [2 ^ 20000, 10 ^ 4300, 10 ^ 4300 - 1]

/-- The case named `fn` applied to `args` (encoded with `enc`). -/
def call (fn : String) (args : List String) (run : Unit → String) : Case :=
  ⟨" ".intercalate (fn :: args), run⟩

/-- `Nat` arithmetic, comparisons, shifts, bitwise operations and powers. -/
def natCases : List Case := Id.run do
  let mut out : Array Case := #[]
  for a in nats do
    for b in nats do
      out := out.push (call "natArith" [enc a, enc b] fun _ => enc (natArith a b))
      out := out.push (call "natCmp" [enc a, enc b] fun _ => enc (natCmp a b))
      out := out.push (call "natBits" [enc a, enc b] fun _ => enc (natBits a b))
    for k in natShiftAmounts do
      out := out.push (call "natShifts" [enc a, enc k] fun _ => enc (natShifts a k))
    for k in natPowers do
      out := out.push (call "natPow" [enc a, enc k] fun _ => enc (natPow a k))
  return out.toList

/-- `Int` arithmetic (Euclidean `/` and `%`), comparisons, negation. -/
def intCases : List Case := Id.run do
  let mut out : Array Case := #[]
  for a in ints do
    out := out.push (call "intUnary" [enc a] fun _ => enc (intUnary a))
    for b in ints do
      out := out.push (call "intArith" [enc a, enc b] fun _ => enc (intArith a b))
      out := out.push (call "intCmp" [enc a, enc b] fun _ => enc (intCmp a b))
  return out.toList

/-- `UInt8`: wrapping, shifts modulo the width, `Nat.toUInt8`. -/
def u8Cases : List Case := Id.run do
  let mut out : Array Case := #[]
  for a in uvals 8 do
    let x := a.toUInt8
    out := out.push (call "u8Unary" [enc a] fun _ => enc (u8Unary x))
    for b in uvals 8 do
      let y := b.toUInt8
      out := out.push (call "u8Arith" [enc a, enc b] fun _ => enc (u8Arith x y))
      out := out.push (call "u8Bits" [enc a, enc b] fun _ => enc (u8Bits x y))
      out := out.push (call "u8Cmp" [enc a, enc b] fun _ => enc (u8Cmp x y))
    for k in shiftsBeyond 8 do
      out := out.push (call "u8Bits" [enc a, enc k.toUInt8] fun _ => enc (u8Bits x k.toUInt8))
  for k in nats do
    out := out.push (call "u8OfNat" [enc k] fun _ => enc (u8OfNat k))
  return out.toList

/-- `UInt16`. -/
def u16Cases : List Case := Id.run do
  let mut out : Array Case := #[]
  for a in uvals 16 do
    let x := a.toUInt16
    out := out.push (call "u16Unary" [enc a] fun _ => enc (u16Unary x))
    for b in uvals 16 do
      let y := b.toUInt16
      out := out.push (call "u16Arith" [enc a, enc b] fun _ => enc (u16Arith x y))
      out := out.push (call "u16Bits" [enc a, enc b] fun _ => enc (u16Bits x y))
      out := out.push (call "u16Cmp" [enc a, enc b] fun _ => enc (u16Cmp x y))
    for k in shiftsBeyond 16 do
      out := out.push (call "u16Bits" [enc a, enc k.toUInt16] fun _ => enc (u16Bits x k.toUInt16))
  for k in nats do
    out := out.push (call "u16OfNat" [enc k] fun _ => enc (u16OfNat k))
  return out.toList

/-- `UInt32`. -/
def u32Cases : List Case := Id.run do
  let mut out : Array Case := #[]
  for a in uvals 32 do
    let x := a.toUInt32
    out := out.push (call "u32Unary" [enc a] fun _ => enc (u32Unary x))
    for b in uvals 32 do
      let y := b.toUInt32
      out := out.push (call "u32Arith" [enc a, enc b] fun _ => enc (u32Arith x y))
      out := out.push (call "u32Bits" [enc a, enc b] fun _ => enc (u32Bits x y))
      out := out.push (call "u32Cmp" [enc a, enc b] fun _ => enc (u32Cmp x y))
    for k in shiftsBeyond 32 do
      out := out.push (call "u32Bits" [enc a, enc k.toUInt32] fun _ => enc (u32Bits x k.toUInt32))
  for k in nats do
    out := out.push (call "u32OfNat" [enc k] fun _ => enc (u32OfNat k))
  return out.toList

/-- `UInt64`, unsigned above 2^63. -/
def u64Cases : List Case := Id.run do
  let mut out : Array Case := #[]
  for a in uvals 64 do
    let x := a.toUInt64
    out := out.push (call "u64Unary" [enc a] fun _ => enc (u64Unary x))
    for b in uvals 64 do
      let y := b.toUInt64
      out := out.push (call "u64Arith" [enc a, enc b] fun _ => enc (u64Arith x y))
      out := out.push (call "u64Bits" [enc a, enc b] fun _ => enc (u64Bits x y))
      out := out.push (call "u64Cmp" [enc a, enc b] fun _ => enc (u64Cmp x y))
    for k in shiftsBeyond 64 do
      out := out.push (call "u64Bits" [enc a, enc k.toUInt64] fun _ => enc (u64Bits x k.toUInt64))
  for k in nats do
    out := out.push (call "u64OfNat" [enc k] fun _ => enc (u64OfNat k))
  let big : UInt64 := 0xFFFF_FFFF_FFFF_FFF0
  let half : UInt64 := 0x8000_0000_0000_0000
  for (xs, ys) in [([1000, big, 5, half], [1000, big, 6, half]), ([], []), ([half], [half, 1])] do
    out := out.push (call "u64PairsEq" [enc xs, enc ys] fun _ => enc (u64PairsEq xs ys))
  return out.toList

/-- `String`s of code points. -/
def stringCases : List Case := Id.run do
  let mut out : Array Case := #[]
  for s in strings do
    out := out.push (call "strLen" [enc s] fun _ => enc (strLen s))
    out := out.push (call "strChars" [enc s] fun _ => enc (strChars s))
    out := out.push (call "strOfChars" [enc s.toList] fun _ => enc (strOfChars s.toList))
    out := out.push (call "strUpper" [enc s] fun _ => enc (strUpper s))
    for c in ['a', 'é', '𝄞', '\u0000'] do
      out := out.push (call "strPush" [enc s, enc c] fun _ => enc (strPush s c))
      out := out.push (call "charsOps" [enc s, enc c] fun _ => enc (charsOps s c))
  for s in ["abba", "abcba", "aé𝄞éa"] do
    out := out.push (call "charsOps" [enc s, enc 'b'] fun _ => enc (charsOps s 'b'))
  return out.toList

/-- `Char`s. -/
def charCases : List Case := Id.run do
  let mut out : Array Case := #[]
  for c in chars do
    out := out.push (call "charCode" [enc c] fun _ => enc (charCode c))
    out := out.push (call "charVsLits" [enc c] fun _ => enc (charVsLits c))
    out := out.push (call "charClass" [enc c] fun _ => enc (charClass c))
    out := out.push (call "charCase" [enc c] fun _ => enc (charCase c))
    for d in chars do
      out := out.push (call "charCmp" [enc c, enc d] fun _ => enc (charCmp c d))
  for k in charNats do
    out := out.push (call "charOfNat" [enc k] fun _ => enc (charOfNat k))
  return out.toList

/-- Panics return the type's default. -/
def panicCases : List Case := Id.run do
  let mut out : Array Case := #[]
  for xs in [[], [7], [1, 2, 3]] do
    for k in [0, 1, 2, 5] do
      out := out.push (call "bangs" [enc xs, enc k] fun _ => enc (bangs xs k))
    out := out.push (call "panicTail" [enc xs] fun _ => enc (panicTail xs))
  for k in [0, 1, 3] do
    out := out.push (call "arrBang" [enc #["a", "b"], enc k] fun _ => enc (arrBang #["a", "b"] k))
    out := out.push (call "panicStr" [enc k] fun _ => enc (panicStr k))
  for k in hugeNats do
    out := out.push (call "panicStr" [enc k] fun _ => enc (panicStr k))
  for o in [none, some (-4)] do
    out := out.push (call "optBang" [enc o] fun _ => enc (optBang o))
  for s in ["", "xy", "𝄞"] do
    out := out.push (call "panicChar" [enc s] fun _ => enc (panicChar s))
  return out.toList

/-- Hash sets and maps whose results do not depend on their order. -/
def setCases : List Case := Id.run do
  let mut out : Array Case := #[]
  for (xs, ys) in [([], []), ([1, 2, 2, -3], [2]), ([5, 5], [5, 7]), ([0, 2 ^ 70, -(2 ^ 70)], [1])] do
    out := out.push (call "setOps" [enc xs, enc ys] fun _ => enc (setOps xs ys))
  let setInputs : List (List Int × List Int) := [([], []), ([1], []), ([], [2]), ([1, 2, 3], [2, 3, 4]),
    ([2, 4], [2, 4]), ([4, 2, 2], [2, 4]), ([-1, 0, 5], [7, 9]), ([6, 8, -2], [8]),
    ([2 ^ 70, -(2 ^ 70), 2 ^ 64], [2 ^ 64, 3]), ([1, 1, 1], [1])]
  for (xs, ys) in setInputs do
    out := out.push (call "setAlgebra" [enc xs, enc ys] fun _ => enc (setAlgebra xs ys))
  let mapInputs : List (List (Int × Nat) × List (Int × Nat)) := [([], []), ([(1, 1)], []),
    ([], [(2, 9)]), ([(1, 10), (2, 20)], [(2, 21), (3, 30)]), ([(1, 1), (1, 2), (4, 0)], [(1, 3), (1, 4)]),
    ([(-2, 6), (3, 1)], [(-2, 6)]), ([(2 ^ 70, 2 ^ 70), (5, 7)], [(2 ^ 70, 1), (6, 2 ^ 64)])]
  for (xs, ys) in mapInputs do
    out := out.push (call "mapAlgebra" [enc xs, enc ys] fun _ => enc (mapAlgebra xs ys))
  let keyInputs : List (List (Int × Nat) × List (String × Nat)) := [([], []),
    ([(1, 2), (1, 2), (-1, 2), (1, 3)], [("a", 1), ("a", 1), ("b", 2), ("a", 2), ("", 0)]),
    ([(2 ^ 70, 2 ^ 70), (2 ^ 70, 2 ^ 70)], [("a", 1)]), ([(0, 0)], [("é", 2 ^ 64), ("b", 2)])]
  for (ps, qs) in keyInputs do
    out := out.push (call "valueKeys" [enc ps, enc qs] fun _ => enc (valueKeys ps qs))
  let freeInputs : List (List Int × List (String × Nat)) := [([], []),
    ([1, 2, 2, 5], [("a", 1), ("b", 2), ("a", 3)]), ([-4, 4], [("", 0)]),
    ([2 ^ 70, 3], [("b", 5), ("c", 2), ("d", 1)])]
  for (xs, ps) in freeInputs do
    out := out.push (call "orderFree" [enc xs, enc ps] fun _ => enc (orderFree xs ps))
  return out.toList

/-- `List` and `Array` functions, `String.splitOn`. -/
def listCases : List Case := Id.run do
  let mut out : Array Case := #[]
  for s in strings do
    out := out.push (call "distinctChars" [enc s] fun _ => enc (distinctChars s))
  for xs in [[], [7], [1, 2, 3], [5, 3, 10, 1]] do
    out := out.push (call "foldrOps" [enc xs] fun _ => enc (foldrOps xs))
  for xs in [[], [-3], [4, -1, 2 ^ 70]] do
    out := out.push (call "idxOps" [enc xs] fun _ => enc (idxOps xs.toArray))
  for s in splitStrings do
    for sep in seps do
      out := out.push (call "strSplitOn" [enc s, enc sep] fun _ => enc (strSplitOn s sep))
  return out.toList

/-- An enum switch into a join point, simultaneous assignment, closures built in loops. -/
def loopCases : List Case := Id.run do
  let mut out : Array Case := #[]
  for (c, name) in [(Color.red, "red"), (.green, "green"), (.blue, "blue")] do
    for k in [0, 5, 2 ^ 64] do
      out := out.push (call "pick" [name, enc k] fun _ => enc (pick c k))
  for k in [0, 1, 2, 5, 100] do
    out := out.push (call "swapLoop" [enc k, "10", "20"] fun _ => enc (swapLoop k 10 20))
  for xs in [[], [1, 2, 3], [5, 0, 7], [1, 5, 3], [2 ^ 64, 1]] do
    out := out.push (call "captureLoop" [enc xs] fun _ => enc (captureLoop xs))
    out := out.push (call "closures" [enc xs] fun _ => enc (closures xs))
    out := out.push (call "selfRefs" [enc xs] fun _ => enc (selfRefs xs))
    for y in [0, 4, 10] do
      out := out.push (call "adders" [enc xs, enc y] fun _ => enc (adders xs y))
      out := out.push (call "pickers" [enc xs, enc y] fun _ => enc (pickers xs y))
  return out.toList

/-- Every case, in sections: one long `do` block is too deep for the lowering
leanto uses. -/
@[leanto] def cases : List Case :=
  natCases ++ intCases ++ u8Cases ++ u16Cases ++ u32Cases ++ u64Cases ++ stringCases ++ charCases ++ panicCases ++ setCases ++ listCases ++ loopCases

end Fixtures.Replay.Semantics
