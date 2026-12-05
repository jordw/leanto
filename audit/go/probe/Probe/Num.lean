import Leanto
/-! Differential probe of number semantics: each `@[leanto]` function maps
an index to a line of results; Lean writes the lines it computes to
expected/num_*.txt (the #eval at the end), and the Go driver
(audit/go/driver) recomputes them with the generated code. -/
namespace Probe.Num

def natEdges : List Nat :=
  [0, 1, 2, 3, 7, 255, 256, 65535, 65536, 2^31 - 1, 2^31, 2^32 - 1, 2^32, 2^53 - 1, 2^53, 2^53 + 1,
   2^63 - 1, 2^63, 2^63 + 1, 2^64 - 1, 2^64, 2^64 + 1, 2^65, 2^96 + 12345, 2^127, 2^128 - 1, 2^128,
   10^30, 3^50, 2^200 + 7]

def intEdges : List Int :=
  natEdges.map Int.ofNat ++ natEdges.map (fun n => -Int.ofNat n) ++ [-(2^63 : Int) - 1, -(2^63 : Int) + 1]

@[leanto] def natPair (i : Nat) : String :=
  let n := natEdges.length
  let a := natEdges.getD (i / n) 0
  let b := natEdges.getD (i % n) 0
  s!"{a + b} {a - b} {a * b} {a / b} {a % b} {decide (a < b)} {decide (a ≤ b)} {a == b} " ++
  s!"{a &&& b} {a ||| b} {a ^^^ b} {a >>> (b % 300)} {a <<< (b % 70)} {Nat.min a b} {Nat.max a b} " ++
  s!"{a ^ (b % 5)}"

@[leanto] def natPairCount : Nat := natEdges.length * natEdges.length

@[leanto] def intPair (i : Nat) : String :=
  let n := intEdges.length
  let a := intEdges.getD (i / n) 0
  let b := intEdges.getD (i % n) 0
  s!"{a + b} {a - b} {a * b} {a / b} {a % b} " ++
  s!"{Int.bmod a b.natAbs} {Int.bdiv a b.natAbs} {decide (a < b)} {decide (a ≤ b)} {a == b} {min a b} {max a b} {-a} {a.toNat} {a.natAbs} " ++
  s!"{a ^ (b.natAbs % 4)} {Int.sign a} {a.emod 7}"

@[leanto] def intPairCount : Nat := intEdges.length * intEdges.length

@[leanto] def uints (i : Nat) : String :=
  let n := natEdges.length
  let a := natEdges.getD (i / n) 0
  let b := natEdges.getD (i % n) 0
  let a8 := a.toUInt8
  let b8 := b.toUInt8
  let a16 := a.toUInt16
  let b16 := b.toUInt16
  let a32 := a.toUInt32
  let b32 := b.toUInt32
  let a64 := a.toUInt64
  let b64 := b.toUInt64
  s!"{a8 + b8} {a8 - b8} {a8 * b8} {a8 / b8} {a8 % b8} {a8 <<< b8} {a8 >>> b8} {a8 &&& b8} {~~~a8} {decide (a8 < b8)} " ++
  s!"{a16 + b16} {a16 - b16} {a16 * b16} {a16 / b16} {a16 % b16} {a16 <<< b16} {a16 >>> b16} {~~~a16} " ++
  s!"{a32 + b32} {a32 - b32} {a32 * b32} {a32 / b32} {a32 % b32} {a32 <<< b32} {a32 >>> b32} {~~~a32} " ++
  s!"{a64 + b64} {a64 - b64} {a64 * b64} {a64 / b64} {a64 % b64} {a64 <<< b64} {a64 >>> b64} {~~~a64} {a64 ^^^ b64} " ++
  s!"{a8.toNat + a64.toNat} {a64.toUInt8} {a8.toUInt64} {a32.toUInt16} {a16.toUInt32} {a64.toUInt32} " ++
  s!"{(0 : UInt8) - a8}"

@[leanto] def uintsCount : Nat := natEdges.length * natEdges.length

#eval show IO Unit from do
  IO.FS.writeFile "expected/num_nat.txt" (String.intercalate "\n" ((List.range natPairCount).map natPair) ++ "\n")
  IO.FS.writeFile "expected/num_int.txt" (String.intercalate "\n" ((List.range intPairCount).map intPair) ++ "\n")
  IO.FS.writeFile "expected/num_uint.txt" (String.intercalate "\n" ((List.range uintsCount).map uints) ++ "\n")
end Probe.Num
