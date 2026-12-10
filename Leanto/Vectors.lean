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

/-- A `Nat`: small values most often (0, 1, a few), then up to 2^16, then
up to 2^64. -/
def genNat : Gen Nat := do
  let k ← below 100
  if k < 50 then below 16
  else if k < 90 then below 65536
  else return (← next).toNat

/-- An `Int`: a `Nat`, negated half the time. -/
def genInt : Gen Int := do
  let n ← genNat
  return if (← next) % 2 == 0 then (n : Int) else -(n : Int)

def genBool : Gen Bool := do return (← next) % 2 == 0

def genUInt8 : Gen UInt8 := do return (← next).toUInt8
def genUInt16 : Gen UInt16 := do return (← next).toUInt16
def genUInt32 : Gen UInt32 := do return (← next).toUInt32
def genUInt64 : Gen UInt64 := next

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

end Leanto.Vectors
