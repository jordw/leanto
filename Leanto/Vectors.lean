import Leanto.Json

/-!
# `leanto vectors`: the generators the vector programs run

`leanto vectors <Module>` (Leanto/Vectors/Plan.lean) writes a Lean program
that imports `Leanto.Vectors` and draws argument values with the generators
here, from a seed, in a fixed order: the same seed, count and Lean code
give the same values, byte for byte. Each function's draws come from their
own stream (`streamOf`), so adding a function never changes another's.

Values are drawn only; results are Lean's own (the program calls the
function and encodes its result with `Leanto.encodeJson`), so no expected
value is written by leanto or by a person.

The distribution is part of the output: changing a draw changes every host's
vectors (see proposals/vectors.md, "Input generation").
-/

namespace Leanto.Vectors

/-- A generator: a state monad over the 64-bit SplitMix state. -/
abbrev Gen := StateM UInt64

/-- SplitMix64's output step (Steele, Lea and Flood 2014): the next 64 bits. -/
def next : Gen UInt64 := do
  let s := (← get) + 0x9E3779B97F4A7C15
  set s
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  return z ^^^ (z >>> 31)

/-- A number below `n` (0 when `n` is 0). -/
def below (n : Nat) : Gen Nat := do
  let r := (← next).toNat
  return if n == 0 then 0 else r % n

/-- FNV-1a of a name's UTF-8 bytes: a stream's identity, with no hashing
library (whose values may change between releases). -/
def fnv1a (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001B3) 0xCBF29CE484222325

/-- The start of the stream of one function: the seed, mixed with its name. -/
def streamOf (seed : UInt64) (fn : String) : UInt64 :=
  (seed ^^^ fnv1a fn) * 0x9E3779B97F4A7C15 + 1

/-- The integer edges a draw must be able to hit on purpose: the values a
codec or a foreign `number` gets wrong (0 and 1, `2^32 ± 1`, the float53
edges `2^53 ± 1`, `2^63`, `2^64 - 1`, and `2^64` itself, which no machine
word holds but a `Nat` does). A uniform draw never lands on one of these, so
they are their own bucket, as in `genIntN`. -/
def natBounds : Array Nat :=
  #[0, 1, 2, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 32 + 1, 2 ^ 53 - 1, 2 ^ 53, 2 ^ 53 + 1,
    2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1]

/-- One of `bs`, uniformly. -/
def pickOf (bs : Array Nat) : Gen Nat := do
  return bs[← below bs.size]!

/-- A `Nat`: small values most often (0, 1, a few), then up to 2^16, then
the bounds of `natBounds` on purpose, then a uniform value up to 2^64. -/
def genNat : Gen Nat := do
  let k ← below 100
  if k < 40 then below 16
  else if k < 65 then below 65536
  else if k < 85 then pickOf natBounds
  else return (← next).toNat

/-- An `Int`: a `Nat`, negated half the time (so every bound above also
occurs negated: `-1`, `-(2^53 + 1)`, `-2^63`, …). -/
def genInt : Gen Int := do
  let n ← genNat
  return if (← next) % 2 == 0 then (n : Int) else -(n : Int)

def genBool : Gen Bool := do return (← next) % 2 == 0

/-- `UIntN` (N = `bits`): a quarter small, a quarter the bounds that fit
(0, 1, 2, `max - 1`, `max`, and every `natBounds` edge up to `max`), and
half uniform over the range. The result is in range. -/
def genUIntN (bits : Nat) : Gen Nat := do
  let maxN := 2 ^ bits - 1
  match (← below 4) with
  | 0 => below 16
  | 1 => pickOf (#[0, 1, 2, maxN - 1, maxN] ++ natBounds.filter (· ≤ maxN))
  | _ => return (← next).toNat % 2 ^ bits

def genUInt8 : Gen UInt8 := do return (← genUIntN 8).toUInt8
def genUInt16 : Gen UInt16 := do return (← genUIntN 16).toUInt16
def genUInt32 : Gen UInt32 := do return (← genUIntN 32).toUInt32
def genUInt64 : Gen UInt64 := do return (← genUIntN 64).toUInt64

/-- `IntN` (N = `bits`): a quarter each a small value (within ±16), a bound or
its neighbour (min, min+1, max-1, max), a uniform value over the range, and
(the rest of the quarters) the uniform draw again: the bounds are the cases a
decoder gets wrong, so they are drawn on purpose. The result is in range. -/
def genIntN (bits : Nat) : Gen Int := do
  let lo : Int := -((2 : Int) ^ (bits - 1))
  let hi : Int := (2 : Int) ^ (bits - 1) - 1
  match (← below 4) with
  | 0 => return ((← below 33 : Nat) : Int) - 16
  | 1 =>
    match (← below 4) with
    | 0 => return lo
    | 1 => return lo + 1
    | 2 => return hi - 1
    | _ => return hi
  | _ =>
    let x : Int := ((← next).toNat % 2 ^ bits : Nat)
    return if x ≥ (2 : Int) ^ (bits - 1) then x - (2 : Int) ^ bits else x

def genInt8 : Gen Int8 := do return Int8.ofInt (← genIntN 8)
def genInt16 : Gen Int16 := do return Int16.ofInt (← genIntN 16)
def genInt32 : Gen Int32 := do return Int32.ofInt (← genIntN 32)
def genInt64 : Gen Int64 := do return Int64.ofInt (← genIntN 64)

/-- A `Char`: ASCII, the BMP below the surrogates, the code points above the
BMP (astral, 4 bytes in UTF-8), or a boundary scalar value. Never a surrogate
(Lean has no such `Char`): `Char.ofNat` of a non-surrogate is the character. -/
def genChar : Gen Char := do
  let n : Nat ← match (← below 4) with
    | 0 => below 128
    | 1 => (128 + ·) <$> below (0xD800 - 128)
    | 2 => (0x10000 + ·) <$> below (0x110000 - 0x10000)
    | _ => do
      let boundary : Array Nat := #[0, 0x7F, 0xD7FF, 0xE000, 0x10FFFF]
      pure boundary[← below boundary.size]!
  return Char.ofNat n

/-- The NaN a draw gives: Lean's canonical NaN (positive, no payload), which
the codec format's decoders also produce. -/
def canonicalNaN : Float := Float.ofBits 0x7ff8000000000000

def canonical (f : Float) : Float := if f.isNaN then canonicalNaN else f

/-- A `Float`: a third each a special value (signed zeros, ±1, ±0.5, ±∞,
NaN, the largest finite values, the least subnormal, the least normal), a
finite value (a `Nat` scaled by a power of two, either sign), or uniform bits
(every bit pattern, NaN canonicalised). -/
def genFloat : Gen Float := do
  let specials : Array Float := #[0.0, -0.0, 1.0, -1.0, 0.5, -0.5,
    1.0 / 0.0, -1.0 / 0.0, 0.0 / 0.0, Float.ofBits 0x7FEFFFFFFFFFFFFF,
    Float.ofBits 0xFFEFFFFFFFFFFFFF, Float.ofBits 1,
    Float.ofBits 0x0010000000000000, Float.ofBits 0x8010000000000000]
  let f : Float ← match (← below 3) with
    | 0 => pure specials[← below specials.size]!
    | 1 => do
      let m := (← genNat).toFloat
      let e : Int := ((← below 2000 : Nat) : Int) - 1000
      let s : Float := if (← genBool) then -1.0 else 1.0
      pure (s * Float.scaleB m e)
    | _ => Float.ofBits <$> next
  return canonical f

/-- The characters strings are drawn from: ASCII, a digit, a space, the JSON
escapes, and code points beyond ASCII (2, 3 and 4 bytes in UTF-8). -/
def alphabet : Array Char :=
  #['a', 'b', 'Z', '0', '9', ' ', '"', '\\', '\n', '\t', 'é', 'ß', '日', '😀', Char.ofNat 0x7F, Char.ofNat 0x1]

/-- A string of 0 to 12 characters. -/
def genString : Gen String := do
  let n ← below 13
  let mut cs : List Char := []
  for _ in [0:n] do
    cs := alphabet[← below alphabet.size]! :: cs
  return String.ofList cs.reverse

/-- A list: 0 to 8 elements, and one time in 8 0 to 24. -/
def genList (g : Gen α) : Gen (List α) := do
  let n ← (do
    if (← below 8) == 0 then below 25 else below 9)
  let mut out : List α := []
  for _ in [0:n] do
    out := (← g) :: out
  return out.reverse

def genArray (g : Gen α) : Gen (Array α) := do return (← genList g).toArray

/-- `none` one time in four. -/
def genOption (g : Gen α) : Gen (Option α) := do
  if (← below 4) == 0 then return none
  return some (← g)

/-- The JSON line of one vector: the function's name, its arguments and its
result, each already encoded (`Leanto.encodeJson`). -/
def line (fn : String) (args : List String) (result : String) : String :=
  "{\"fn\":" ++ Leanto.EncodeJson.str fn ++ ",\"args\":[" ++ ",".intercalate args ++
    "],\"result\":" ++ result ++ "}"

/-- The line of a function the program refused while drawing (`reason`: why),
read by `leanto vectors`, which then refuses or skips the function. -/
def refused (fn reason : String) : String :=
  "{\"refused\":" ++ Leanto.EncodeJson.str fn ++ ",\"reason\":" ++ Leanto.EncodeJson.str reason ++ "}"

/-- The progress line the program prints (and flushes) before computing draw
`index` of `fn`: if the Lean process then dies or hangs inside that draw,
`leanto vectors` can name the function and the draw from what was printed.
Not a vector line; `leanto vectors` drops these. -/
def drawLine (fn : String) (index : Nat) : String :=
  "{\"draw\":" ++ Leanto.EncodeJson.str fn ++ ",\"index\":" ++ toString index ++ "}"

end Leanto.Vectors
