import Examples.Numbers
import Examples.Spike

/-! Conformance vectors for number semantics (plan.md §3.4), computed by Lean:
`Nat` and `Int` arithmetic on edge values, including values beyond 64 bits
(where runtimes switch to big integers), division and modulo by zero,
Euclidean `Int` division, `UIntN` wrapping and shifts, and `String.length`.
Numbers are JSON strings (§3.5). -/

open Lean Examples.Numbers

def nat (n : Nat) : Json := .str (toString n)
def int (n : Int) : Json := .str (toString n)

def nats : List Nat :=
  [0, 1, 2, 3, 7, 10, 2^32 - 1, 2^63, 2^64 - 1, 2^64, 2^64 + 1, 2^65 + 3, 2^128 - 1, 10^30]

def ints : List Int :=
  [0, 1, -1, 2, -2, 3, -3, 7, -7, 2^63 - 1, -2^63, 2^63, -2^63 - 1, 2^64, -2^64 - 5, 10^30,
   -10^30 - 7]

def natRows : List Json := nats.flatMap fun a => nats.map fun b => Json.mkObj [
  ("a", nat a), ("b", nat b), ("add", nat (a + b)), ("sub", nat (a - b)), ("mul", nat (a * b)),
  ("div", nat (a / b)), ("mod", nat (a % b)), ("lt", .bool (decide (a < b))),
  ("le", .bool (decide (a ≤ b))), ("max", nat (max a b)), ("min", nat (min a b))]

def shiftRows : List Json := nats.flatMap fun a => [0, 1, 3, 63, 64, 65, 130].map fun k => Json.mkObj [
  ("a", nat a), ("k", nat k), ("shl", nat (a <<< k)), ("shr", nat (a >>> k))]

def intRows : List Json := ints.flatMap fun a => ints.map fun b => Json.mkObj [
  ("a", int a), ("b", int b), ("add", int (a + b)), ("sub", int (a - b)), ("mul", int (a * b)),
  ("div", int (a / b)), ("mod", int (a % b)), ("lt", .bool (decide (a < b))),
  ("le", .bool (decide (a ≤ b))), ("neg", int (-a)), ("toNat", nat a.toNat),
  ("natAbs", nat a.natAbs), ("divMod", .arr #[int (divMod a b).1, int (divMod a b).2]),
  ("intOps", int (intOps a b)), ("sign", int (sign a))]

def u64s : List UInt64 := [0, 1, 2, 5, 2^32, 2^63, 2^64 - 1, 6364136223846793005]
def u32s : List UInt32 := [0, 1, 7, 2^31, 2^32 - 1, 0x12345678]
def u8s : List UInt8 := [0, 1, 3, 5, 128, 255]

def uintRows : Json := Json.mkObj [
  ("wrap64", .arr (u64s.flatMap fun a => u64s.map fun b =>
    Json.arr #[nat a.toNat, nat b.toNat, nat (wrap64 a b).toNat]).toArray),
  ("wrap8", .arr (u8s.flatMap fun a => u8s.map fun b =>
    Json.arr #[nat a.toNat, nat b.toNat, nat (wrap8 a b).toNat]).toArray),
  ("mix", .arr (u32s.map fun a => Json.arr #[nat a.toNat, nat (mix a).toNat]).toArray),
  ("udiv", .arr (u32s.flatMap fun a => u32s.map fun b =>
    Json.arr #[nat a.toNat, nat b.toNat, nat (udiv a b).1.toNat, nat (udiv a b).2.toNat]).toArray),
  ("u8ToNat", .arr (u8s.map fun a => Json.arr #[nat a.toNat, nat (u8ToNat a)]).toArray),
  ("natToU16", .arr (nats.map fun n => Json.arr #[nat n, nat (natToU16 n).toNat]).toArray)]

def strings : List String := ["", "a", "é", "👍é", "日本語", "a\u0000b", "𝔸𝔹"]

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("nat", .arr natRows.toArray), ("shift", .arr shiftRows.toArray), ("int", .arr intRows.toArray),
    ("uint", uintRows),
    ("strLength", .arr (strings.map fun s =>
      Json.arr #[.str s, nat (Examples.Spike.stdOps s 3 [] #[]).1]).toArray)]).pretty
