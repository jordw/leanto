import Leanto
/-! Numeric semantics: Nat/Int (small and big), Int division variants, UIntN
wrapping, shifts. Every result is a string computed by the same function in
Lean (Main) and in the generated Rust (harness). -/
namespace Probe.Num

@[leanto] def natOps (a b : Nat) : List String :=
  [toString (a + b), toString (a - b), toString (a * b), toString (a / b),
   toString (a % b), toString (a ^ (b % 70)), toString (a &&& b), toString (a ||| b),
   toString (a ^^^ b), toString (a >>> (b % 200)), toString (a <<< (b % 70)),
   toString (decide (a < b)), toString (decide (a ≤ b)), toString (a == b),
   toString (max a b), toString (min a b)]

@[leanto] def intOps (a b : Int) : List String :=
  [toString (a + b), toString (a - b), toString (a * b), toString (a / b),
   toString (a % b), toString (-a), toString a.toNat, toString a.natAbs,
   toString (decide (a < b)), toString (a == b)]

@[leanto] def u8Ops (a b : UInt8) : List String :=
  [toString (a + b).toNat, toString (a - b).toNat, toString (a * b).toNat,
   toString (a / b).toNat, toString (a % b).toNat, toString (a <<< b).toNat,
   toString (a >>> b).toNat, toString (~~~a).toNat, toString (a &&& b).toNat]

@[leanto] def u64Ops (a b : UInt64) : List String :=
  [toString (a + b).toNat, toString (a - b).toNat, toString (a * b).toNat,
   toString (a / b).toNat, toString (a % b).toNat, toString (a <<< b).toNat,
   toString (a >>> b).toNat, toString (~~~a).toNat, toString (UInt64.ofNat (a.toNat * 3 + 2^70)).toNat]

@[leanto] def u32Ops (a b : UInt32) : List String :=
  [toString (a + b).toNat, toString (a - b).toNat, toString (a * b).toNat,
   toString (a <<< b).toNat, toString (a >>> b).toNat]

@[leanto] def natCases : List (Nat × Nat) :=
  [(0, 0), (7, 0), (0, 7), (3, 5), (5, 3), (18446744073709551615, 1),
   (18446744073709551615, 18446744073709551615), (18446744073709551616, 2),
   (2^64, 2^64 - 1), (2^100 + 7, 3), (12345678901234567890123, 98765432109876543210),
   (1, 64), (1, 63), (9223372036854775807, 9223372036854775807)]

@[leanto] def intCases : List (Int × Int) :=
  [(7, 2), (-7, 2), (7, -2), (-7, -2), (0, 0), (5, 0), (-5, 0),
   (-9223372036854775808, -1), (-9223372036854775808, 1), (9223372036854775807, -1),
   (-(2^64), 3), (2^64, -3), (-(2^100) - 1, 7), (-(2^100) - 1, -7), (2^100, -(2^65)),
   (-9223372036854775807 - 1, 2)]

@[leanto] def u8Cases : List (Nat × Nat) :=
  [(200, 100), (0, 1), (255, 255), (7, 0), (1, 7), (1, 8), (1, 9), (128, 200)]

@[leanto] def u64Cases : List (Nat × Nat) :=
  [(18446744073709551615, 1), (0, 1), (1, 63), (1, 64), (1, 65), (5, 0),
   (12345678901234567, 4294967297)]

@[leanto] def u32Cases : List (Nat × Nat) :=
  [(4294967295, 1), (0, 1), (1, 31), (1, 32), (1, 33)]

@[leanto] def report : List String :=
  natCases.map (fun (a, b) => s!"nat {a} {b}: {natOps a b}") ++
  intCases.map (fun (a, b) => s!"int {a} {b}: {intOps a b}") ++
  u8Cases.map (fun (a, b) => s!"u8 {a} {b}: {u8Ops (UInt8.ofNat a) (UInt8.ofNat b)}") ++
  u64Cases.map (fun (a, b) => s!"u64 {a} {b}: {u64Ops (UInt64.ofNat a) (UInt64.ofNat b)}") ++
  u32Cases.map (fun (a, b) => s!"u32 {a} {b}: {u32Ops (UInt32.ofNat a) (UInt32.ofNat b)}")

end Probe.Num
