import Lean

/-! Conformance vectors for the semantics every runtime must preserve
(plan.md §3.4), computed by Lean: `Nat` subtraction truncates, division and
modulo by zero, Euclidean `Int` `/` and `%`, `UIntN` wrapping and shifts
modulo the width, `String.length` in code points. Operands cross the
64-bit boundaries where a runtime's fast path switches to big integers.
JSON as in §3.5: integers are decimal strings. -/

open Lean

def str (n : Int) : Json := .str (toString n)

def case (op : String) (args : List Int) (r : Int) : Json :=
  Json.mkObj [("op", .str op), ("args", .arr (args.map str).toArray), ("result", str r)]

def nats : List Nat :=
  [0, 1, 3, 5, 7, 256, 2 ^ 32 - 1, 2 ^ 63, 2 ^ 64 - 2, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 2 ^ 128 + 7,
   3 ^ 50]

def ints : List Int :=
  [0, 1, -1, 2, -2, 7, -7, 2 ^ 62, 2 ^ 63 - 1, -(2 ^ 63), -(2 ^ 63) + 1, 2 ^ 63, -(2 ^ 63) - 1,
   2 ^ 64 + 5, -(2 ^ 64) - 5, -(3 ^ 45)]

def natCases : List Json := Id.run do
  let mut out := #[]
  for a in nats do
    for b in nats do
      out := out.push (case "nat_add" [a, b] ((a + b : Nat)))
      out := out.push (case "nat_sub" [a, b] ((a - b : Nat)))
      out := out.push (case "nat_mul" [a, b] ((a * b : Nat)))
      out := out.push (case "nat_div" [a, b] ((a / b : Nat)))
      out := out.push (case "nat_mod" [a, b] ((a % b : Nat)))
      out := out.push (case "nat_lt" [a, b] (if a < b then 1 else 0))
    for s in ([0, 1, 31, 63, 64, 65, 100] : List Nat) do
      out := out.push (case "nat_shr" [a, s] ((a >>> s : Nat)))
      out := out.push (case "nat_shl" [a, s] ((a <<< s : Nat)))
  return out.toList

def intCases : List Json := Id.run do
  let mut out := #[]
  for a in ints do
    out := out.push (case "int_neg" [a] (-a))
    out := out.push (case "int_to_nat" [a] a.toNat)
    out := out.push (case "int_nat_abs" [a] a.natAbs)
    for b in ints do
      out := out.push (case "int_add" [a, b] (a + b))
      out := out.push (case "int_sub" [a, b] (a - b))
      out := out.push (case "int_mul" [a, b] (a * b))
      out := out.push (case "int_div" [a, b] (a / b))
      out := out.push (case "int_mod" [a, b] (a % b))
      out := out.push (case "int_lt" [a, b] (if a < b then 1 else 0))
  return out.toList

/-- `UInt<bits>` operations; operands are `Nat`s reduced by `ofNat`. -/
def uintCases (bits : Nat) (add sub mul div mod shl shr land lor xor : Nat → Nat → Nat)
    (not ofNat : Nat → Nat) : List Json := Id.run do
  let vals : List Nat := [0, 1, 3, 2 ^ (bits - 1), 2 ^ bits - 2, 2 ^ bits - 1, 77, 200]
  let shifts : List Nat := [0, 1, 3, bits - 1, bits, bits + 1, 2 * bits + 3, 255]
  let mut out := #[]
  let op (n : String) := s!"uint{bits}_{n}"
  for a in vals do
    out := out.push (case (op "not") [a] (not a))
    for b in vals do
      out := out.push (case (op "add") [a, b] (add a b))
      out := out.push (case (op "sub") [a, b] (sub a b))
      out := out.push (case (op "mul") [a, b] (mul a b))
      out := out.push (case (op "div") [a, b] (div a b))
      out := out.push (case (op "mod") [a, b] (mod a b))
      out := out.push (case (op "and") [a, b] (land a b))
      out := out.push (case (op "or") [a, b] (lor a b))
      out := out.push (case (op "xor") [a, b] (xor a b))
    for s in shifts do
      out := out.push (case (op "shl") [a, s % 2 ^ bits] (shl a s))
      out := out.push (case (op "shr") [a, s % 2 ^ bits] (shr a s))
  for n in nats do
    out := out.push (case (op "of_nat") [n] (ofNat n))
  return out.toList

def u8 := uintCases 8
  (fun a b => (a.toUInt8 + b.toUInt8).toNat) (fun a b => (a.toUInt8 - b.toUInt8).toNat)
  (fun a b => (a.toUInt8 * b.toUInt8).toNat) (fun a b => (a.toUInt8 / b.toUInt8).toNat)
  (fun a b => (a.toUInt8 % b.toUInt8).toNat) (fun a b => (a.toUInt8 <<< b.toUInt8).toNat)
  (fun a b => (a.toUInt8 >>> b.toUInt8).toNat) (fun a b => (a.toUInt8 &&& b.toUInt8).toNat)
  (fun a b => (a.toUInt8 ||| b.toUInt8).toNat) (fun a b => (a.toUInt8 ^^^ b.toUInt8).toNat)
  (fun a => (~~~a.toUInt8).toNat) (fun a => a.toUInt8.toNat)

def u16 := uintCases 16
  (fun a b => (a.toUInt16 + b.toUInt16).toNat) (fun a b => (a.toUInt16 - b.toUInt16).toNat)
  (fun a b => (a.toUInt16 * b.toUInt16).toNat) (fun a b => (a.toUInt16 / b.toUInt16).toNat)
  (fun a b => (a.toUInt16 % b.toUInt16).toNat) (fun a b => (a.toUInt16 <<< b.toUInt16).toNat)
  (fun a b => (a.toUInt16 >>> b.toUInt16).toNat) (fun a b => (a.toUInt16 &&& b.toUInt16).toNat)
  (fun a b => (a.toUInt16 ||| b.toUInt16).toNat) (fun a b => (a.toUInt16 ^^^ b.toUInt16).toNat)
  (fun a => (~~~a.toUInt16).toNat) (fun a => a.toUInt16.toNat)

def u32 := uintCases 32
  (fun a b => (a.toUInt32 + b.toUInt32).toNat) (fun a b => (a.toUInt32 - b.toUInt32).toNat)
  (fun a b => (a.toUInt32 * b.toUInt32).toNat) (fun a b => (a.toUInt32 / b.toUInt32).toNat)
  (fun a b => (a.toUInt32 % b.toUInt32).toNat) (fun a b => (a.toUInt32 <<< b.toUInt32).toNat)
  (fun a b => (a.toUInt32 >>> b.toUInt32).toNat) (fun a b => (a.toUInt32 &&& b.toUInt32).toNat)
  (fun a b => (a.toUInt32 ||| b.toUInt32).toNat) (fun a b => (a.toUInt32 ^^^ b.toUInt32).toNat)
  (fun a => (~~~a.toUInt32).toNat) (fun a => a.toUInt32.toNat)

def u64 := uintCases 64
  (fun a b => (a.toUInt64 + b.toUInt64).toNat) (fun a b => (a.toUInt64 - b.toUInt64).toNat)
  (fun a b => (a.toUInt64 * b.toUInt64).toNat) (fun a b => (a.toUInt64 / b.toUInt64).toNat)
  (fun a b => (a.toUInt64 % b.toUInt64).toNat) (fun a b => (a.toUInt64 <<< b.toUInt64).toNat)
  (fun a b => (a.toUInt64 >>> b.toUInt64).toNat) (fun a b => (a.toUInt64 &&& b.toUInt64).toNat)
  (fun a b => (a.toUInt64 ||| b.toUInt64).toNat) (fun a b => (a.toUInt64 ^^^ b.toUInt64).toNat)
  (fun a => (~~~a.toUInt64).toNat) (fun a => a.toUInt64.toNat)

def strings : List String := ["", "abc", "é", "👍é", "日本語", "a\u0301", "𝄞x"]

/-- One case per line, so that diffs stay readable. -/
def jsonSection (name : String) (cases : List Json) : String :=
  s!"\"{name}\": [\n" ++ ",\n".intercalate (cases.map (·.compress)) ++ "\n]"

def main : IO Unit := do
  let lens := strings.map fun s => Json.mkObj [("s", .str s), ("length", str s.length)]
  IO.println ("{" ++ ",\n".intercalate [jsonSection "nat" natCases, jsonSection "int" intCases,
    jsonSection "uint" (u8 ++ u16 ++ u32 ++ u64), jsonSection "stringLength" lens] ++ "}")
