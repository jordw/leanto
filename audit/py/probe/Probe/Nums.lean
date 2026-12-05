import Leanto
/-! Numbers: bignum printing, UIntN conversions, Int division, shifts. -/
namespace Probe.Nums

/-- `toString` of a Nat with more than 4300 decimal digits (CPython's
default `int` ↔ `str` conversion limit since 3.11 / 3.10.7). -/
@[leanto] def bigRepr (k : Nat) : String := toString (2 ^ k)

@[leanto] def bigReprLen (k : Nat) : Nat := (toString (2 ^ k)).length

@[leanto] def bigIntRepr (k : Nat) : String := toString (-(2 ^ k : Int))

/-- `String.toNat?` on a long digit string. -/
@[leanto] def parseLen (k : Nat) : Nat :=
  match (String.ofList (List.replicate k '7')).toNat? with
  | some n => n % 1000003
  | none => 0

@[leanto] def u8 (a b : UInt8) : List Nat :=
  [(a + b).toNat, (a - b).toNat, (a * b).toNat, (a / b).toNat, (a % b).toNat,
   (a <<< b).toNat, (a >>> b).toNat, (~~~a).toNat, (a ^^^ b).toNat]

@[leanto] def u64 (a b : UInt64) : List Nat :=
  [(a + b).toNat, (a - b).toNat, (a * b).toNat, (a / b).toNat, (a % b).toNat,
   (a <<< b).toNat, (a >>> b).toNat, (~~~a).toNat]

@[leanto] def conv (n : Nat) : List Nat :=
  [n.toUInt8.toNat, n.toUInt16.toNat, n.toUInt32.toNat, n.toUInt64.toNat,
   n.toUInt64.toUInt8.toNat, n.toUInt8.toUInt64.toNat, n.toUInt32.toUInt16.toNat]

@[leanto] def intOps (a b : Int) : List Int :=
  [a / b, a % b, a.toNat, a.natAbs, Int.ediv a b, Int.emod a b]

@[leanto] def shifts (a b : Nat) : List Nat := [a >>> b, a <<< (b % 70), a &&& b, a ||| b, a ^^^ b]

@[leanto] def logs (n : Nat) : List Nat := [n % 360, n / 7]

@[leanto] def report : String := Id.run do
  let mut out := ""
  out := out ++ s!"bigReprLen 20000 = {bigReprLen 20000}\n"
  out := out ++ s!"bigRepr 20000 % = {(bigRepr 20000).length}\n"
  out := out ++ s!"bigIntRepr 14500 len = {(bigIntRepr 14500).length}\n"
  out := out ++ s!"parseLen 5000 = {parseLen 5000}\n"
  for (a, b) in [(200, 100), (3, 9), (255, 255), (0, 7), (17, 0)] do
    out := out ++ s!"u8 {a} {b} = {u8 (UInt8.ofNat a) (UInt8.ofNat b)}\n"
  for (a, b) in [(2^64 - 1, 2^63), (5, 70), (0, 1), (12345678901234567, 0)] do
    out := out ++ s!"u64 {a} {b} = {u64 (UInt64.ofNat a) (UInt64.ofNat b)}\n"
  for n in [0, 255, 256, 65537, 2^32 + 5, 2^64 + 300, 2^100 - 1] do
    out := out ++ s!"conv {n} = {conv n}\n"
  for a in [-7, 7, 0, -1, 2^70, -(2^70)] do
    for b in [2, -2, 0, 3, -3, 2^65] do
      out := out ++ s!"intOps {a} {b} = {intOps a b}\n"
  for (a, b) in [(1, 200), (2^100, 3), (12345, 1000000), (0, 0)] do
    out := out ++ s!"shifts {a} {b} = {shifts a b}\n"
  for n in [0, 1, 1000000, 2^80 + 7] do
    out := out ++ s!"logs {n} = {logs n}\n"
  return out

#eval IO.print report

end Probe.Nums
