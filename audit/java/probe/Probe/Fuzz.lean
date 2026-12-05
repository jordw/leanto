import Leanto

/-! Differential fuzzing: each function generates its own inputs from a seed
with an LCG written in Lean, applies many operations and returns every
result as text. Lean's #eval and the generated Java must print the same. -/
namespace Probe.Fuzz

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Characters of 1 to 4 UTF-8 bytes, around the UTF-16 surrogate range and U+FFFF. -/
def alphabet : List Char :=
  ['a', 'b', ',', ' ', '0', '9', 'é', '€', '', '￿', '퟿', '𝄞', '😀', 'Z', '\t', 'ı']

def mkString (seed len : Nat) : String × Nat := Id.run do
  let mut s := seed
  let mut out := ""
  for _ in [0:len] do
    s := lcg s
    out := out.push (alphabet[(s / 65536) % alphabet.length]!)
  return (out, s)

def showO : Option String → String
  | none => "none"
  | some x => "some " ++ x

def showB (b : Bool) : String := if b then "T" else "F"

/-- String operations on random text. -/
@[leanto] def strOps (seed : Nat) : List String := Id.run do
  let (a, s1) := mkString seed (seed % 7)
  let (b, s2) := mkString s1 (s1 % 3)
  let k := s2 % 6
  let mut out : List String := []
  out := out ++ [a, toString a.length, toString a.utf8ByteSize, (a.take k).toString, (a.drop k).toString, (a.takeEnd k).toString, (a.dropEnd k).toString]
  out := out ++ [showB (a < b), showB (b < a), showB (a == b), showB (a.startsWith b), showB (a.endsWith b)]
  out := out ++ [showB (a.contains 'é'), a.replace b "<>", "|".intercalate (a.splitOn ","), a.trimAscii.toString]
  out := out ++ [toString (a.toList.map Char.toNat), toString (a.find '€').offset.byteIdx, showO (a.toNat?.map toString), showO (a.toInt?.map toString)]
  out := out ++ [a.takeWhile Char.isAlpha |>.toString, a.dropWhile (· != ',') |>.toString]
  out := out ++ [toString (String.Pos.Raw.get a ⟨k⟩), toString ((String.Pos.Raw.mk k).isValid a), toString (a.toList.mergeSort (· ≤ ·))]
  out := out ++ [(match compare a b with | .lt => "lt" | .eq => "eq" | .gt => "gt"), toString (a.toList.map Char.isUpper), toString (a.toList.map Char.toUpper)]
  out := out ++ [String.ofList (a.toList.reverse), toString (Char.ofNat (s2 % 0x110000)).toNat]
  return out

/-- `Int` operations on random operands, including negative ones and zero. -/
@[leanto] def intOps (seed : Nat) : List String := Id.run do
  let s1 := lcg seed
  let s2 := lcg s1
  let mag := [1, 7, 2 ^ 31, 2 ^ 63, 2 ^ 64 + 3, 10 ^ 30]
  let a : Int := (if s1 % 2 == 0 then -1 else 1) * ((s1 / 7) % (mag[(s1 / 3) % 6]!) : Nat)
  let b : Int := (if s2 % 3 == 0 then -1 else 1) * ((s2 / 7) % (mag[(s2 / 3) % 6]!) : Nat)
  let k := s2 % 70
  [toString a, toString b, toString (a / b), toString (a % b), toString (a.bmod k), toString (a.toNat), toString a.natAbs, toString (a.sign), 
   toString (a ^ (k % 5)), toString (decide (a < b)), toString (max a b), toString (-a), toString (a.emod b)]

/-- `Nat` operations. -/
@[leanto] def natOps (seed : Nat) : List String := Id.run do
  let s1 := lcg seed
  let s2 := lcg s1
  let a := s1 % (2 ^ (s1 % 100))
  let b := s2 % (2 ^ (s2 % 70))
  let k := s2 % 130
  [toString (a - b), toString (a / b), toString (a % b), toString (a.testBit k), toString (a >>> k), toString (a <<< (k % 70)),
   toString (a &&& b), toString (a ||| b), toString (a ^^^ b), String.ofList (Nat.toDigits 16 a),
   toString (a.min b), toString (decide (a ∣ b))]

/-- Fixed-width operations and conversions between widths. -/
@[leanto] def uintOps (seed : Nat) : List String := Id.run do
  let s1 := lcg seed
  let s2 := lcg s1
  let x : UInt64 := s1.toUInt64
  let y : UInt64 := (s2 >>> (s2 % 64)).toUInt64
  let x8 := x.toUInt8
  let y8 := y.toUInt8
  let x16 := x.toUInt16
  let x32 := x.toUInt32
  let y32 := y.toUInt32
  [toString x, toString y, toString (x / y), toString (x % y), toString (x * y), toString (x - y),
   toString (x <<< y), toString (x >>> y), toString (decide (x < y)),
   toString x8, toString (x8 * y8), toString (x8 - y8), toString (x8 <<< y8), toString (x8 >>> y8), toString (x8 / y8),
   toString x16, toString (x16 * x16), toString x32, toString (x32 * y32), toString (x32 <<< y32),
   toString x32.toUInt64, toString x8.toUInt32, toString x8.toNat,
   toString (x.toNat + y.toNat), toString (UInt64.ofNat (s1 * s2)), toString (x.toUInt8.toUInt64),
   toString (x == y), toString (x8 == y8)]

/-- Every result of `f` on seeds `0 … n-1`, one line each. -/
def runAll (f : Nat → List String) (n : Nat) : List String :=
  (List.range n).map fun i => s!"{i}: {f i}"

@[leanto] def strAll (n : Nat) : List String := runAll strOps n
@[leanto] def intAll (n : Nat) : List String := runAll intOps n
@[leanto] def natAll (n : Nat) : List String := runAll natOps n
@[leanto] def uintAll (n : Nat) : List String := runAll uintOps n

end Probe.Fuzz
