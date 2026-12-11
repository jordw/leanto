import Leanto
import Std.Data.HashMap
import Std.Data.HashSet
import Fixtures.Cases

/-!
# Probes for differential fuzzing (tests/fuzz/)

Every probe takes one value and returns one, both of types with JSON codecs,
so one small driver per language runs any of them: decode the input with
the generated codec, call the probe, encode the output (tests/fuzz/README.md).
tests/fuzz/Gen.lean generates random inputs from a seed and a size and has
Lean compute each expected output; `bin/fuzz` runs the same inputs through
every language and diffs. The probes cover the edges where a runtime's
representation differs from Lean's: big and negative numbers, wrapping
fixed-width integers, `Int` division variants, nested `Option`/`Except`,
UTF-8 text and byte positions, boundary indices, maps with compound keys,
updates of values that are also held elsewhere, and the codecs themselves
(`echo*`, also fed malformed JSON).
-/

namespace Fixtures.Fuzz

open Std

/-! ## The driver's own records -/

/-- One input line of a driver: run `probe` on the JSON text `input`. -/
@[leanto] structure FuzzCase where
  id : String
  probe : String
  input : String

/-- One output line: `kind` is `ok` (and `text` the output's JSON), `reject`
(the input did not decode: `text` is the error) or `crash` (anything else). -/
@[leanto] structure FuzzResult where
  id : String
  kind : String
  text : String

/-! ## `Float` -/

/-- Two `Float`s as their raw IEEE-754 bits, every bit pattern equally
likely (the generator picks a random `UInt64`), so the edges are always
exercised: `±Inf`, every NaN *payload* (Lean's `Float.ofBits` canonicalises
a NaN, so the generated code must too), `±0`, subnormals, ties. -/
@[leanto] structure FloatIn where
  a : UInt64
  b : UInt64

@[leanto] structure FloatOut where
  add : Float
  sub : Float
  mul : Float
  div : Float
  neg : Float
  min : Float
  max : Float
  eq : Bool
  lt : Bool
  le : Bool
  isNan : Bool
  isInf : Bool
  isFinite : Bool
  floor : Float
  round : Float
  abs : Float
  sqrt : Float
  toU64 : UInt64
  toU16 : UInt16
  toU8 : UInt8
  bits : UInt64
  str : String
  -- `Float` inside a list: collection `==` and lookups use the same IEEE
  -- `==` (a boxed host float must compare by value, never by reference)
  listEq : Bool
  contains : Bool
  count : Nat
  erase : List Float
  dups : List Float

@[leanto] def floatProbe (x : FloatIn) : FloatOut :=
  let a := Float.ofBits x.a
  let b := Float.ofBits x.b
  { add := a + b, sub := a - b, mul := a * b, div := a / b,
    neg := -a, min := min a b, max := max a b,
    eq := a == b, lt := a < b, le := a ≤ b,
    isNan := a.isNaN, isInf := a.isInf, isFinite := a.isFinite,
    floor := Float.floor a, round := Float.round a, abs := Float.abs a,
    sqrt := Float.sqrt a,
    toU64 := Float.toUInt64 a, toU16 := Float.toUInt16 a, toU8 := Float.toUInt8 a,
    bits := Float.toBits a, str := Float.toString a,
    listEq := ([a, b] : List Float) == [a, b],
    contains := ([a, b] : List Float).contains a,
    count := ([a, a, b] : List Float).count a,
    erase := ([a, b] : List Float).erase a,
    dups := ([a, a, b] : List Float).eraseDups }

/-! ## `Nat` -/

@[leanto] structure NatIn where
  a : Nat
  b : Nat
  k : Nat

@[leanto] structure NatOut where
  add : Nat
  sub : Nat
  mul : Nat
  div : Nat
  mod : Nat
  shl : Nat
  shr : Nat
  land : Nat
  lor : Nat
  xor : Nat
  pow : Nat
  lt : Bool
  le : Bool
  eq : Bool
  max : Nat
  min : Nat
  pred : Nat
  repr : String
  toU8 : UInt8
  toU16 : UInt16
  toU32 : UInt32
  toU64 : UInt64
  toInt : Int
  subInt : Int

@[leanto] def natProbe (x : NatIn) : NatOut :=
  let a := x.a
  let b := x.b
  { add := a + b, sub := a - b, mul := a * b, div := a / b, mod := a % b,
    shl := a <<< (x.k % 300), shr := a >>> x.k, land := a &&& b, lor := a ||| b, xor := a ^^^ b,
    pow := a ^ (x.k % 9), lt := a < b, le := a ≤ b, eq := a == b, max := max a b, min := min a b,
    pred := a - 1, repr := toString a, toU8 := a.toUInt8, toU16 := a.toUInt16, toU32 := a.toUInt32,
    toU64 := a.toUInt64, toInt := (a : Int), subInt := (a : Int) - (b : Int) }

/-! ## `Int` -/

@[leanto] structure IntIn where
  a : Int
  b : Int
  k : Nat

@[leanto] structure IntOut where
  add : Int
  sub : Int
  mul : Int
  div : Int
  mod : Int
  ediv : Int
  emod : Int
  bmod : Int
  neg : Int
  toNat : Nat
  natAbs : Nat
  lt : Bool
  le : Bool
  eq : Bool
  max : Int
  min : Int
  pow : Int
  repr : String
  divNat : Int
  modNat : Int

@[leanto] def intProbe (x : IntIn) : IntOut :=
  let a := x.a
  let b := x.b
  let n : Int := (x.k : Int)
  { add := a + b, sub := a - b, mul := a * b, div := a / b, mod := a % b,

    ediv := Int.ediv a b, emod := Int.emod a b, bmod := Int.bmod a x.k,
    neg := -a, toNat := a.toNat, natAbs := a.natAbs, lt := a < b, le := a ≤ b, eq := a == b,
    max := max a b, min := min a b, pow := a ^ (x.k % 7), repr := toString a,
    divNat := a / n, modNat := a % n }

/-! ## Fixed-width integers -/

@[leanto] structure UIn where
  a8 : UInt8
  b8 : UInt8
  a16 : UInt16
  b16 : UInt16
  a32 : UInt32
  b32 : UInt32
  a64 : UInt64
  b64 : UInt64
  n : Nat

@[leanto] structure U8Out where
  add : UInt8
  sub : UInt8
  mul : UInt8
  div : UInt8
  mod : UInt8
  land : UInt8
  lor : UInt8
  xor : UInt8
  shl : UInt8
  shr : UInt8
  compl : UInt8
  neg : UInt8
  lt : Bool
  le : Bool
  eq : Bool
  toNat : Nat
  ofNat : UInt8

@[leanto] structure U16Out where
  add : UInt16
  sub : UInt16
  mul : UInt16
  div : UInt16
  mod : UInt16
  land : UInt16
  lor : UInt16
  xor : UInt16
  shl : UInt16
  shr : UInt16
  compl : UInt16
  neg : UInt16
  lt : Bool
  le : Bool
  eq : Bool
  toNat : Nat
  ofNat : UInt16

@[leanto] structure U32Out where
  add : UInt32
  sub : UInt32
  mul : UInt32
  div : UInt32
  mod : UInt32
  land : UInt32
  lor : UInt32
  xor : UInt32
  shl : UInt32
  shr : UInt32
  compl : UInt32
  neg : UInt32
  lt : Bool
  le : Bool
  eq : Bool
  toNat : Nat
  ofNat : UInt32

@[leanto] structure U64Out where
  add : UInt64
  sub : UInt64
  mul : UInt64
  div : UInt64
  mod : UInt64
  land : UInt64
  lor : UInt64
  xor : UInt64
  shl : UInt64
  shr : UInt64
  compl : UInt64
  neg : UInt64
  lt : Bool
  le : Bool
  eq : Bool
  toNat : Nat
  ofNat : UInt64

@[leanto] structure UOut where
  w8 : U8Out
  w16 : U16Out
  w32 : U32Out
  w64 : U64Out
  /-- Conversions between the widths. -/
  conv : List Nat

@[leanto] def uintProbe (x : UIn) : UOut :=
  let w8 : U8Out := let a := x.a8; let b := x.b8
    { add := a + b, sub := a - b, mul := a * b, div := a / b, mod := a % b, land := a &&& b,
      lor := a ||| b, xor := a ^^^ b, shl := a <<< b, shr := a >>> b, compl := ~~~a, neg := 0 - a,
      lt := a < b, le := a ≤ b, eq := a == b, toNat := a.toNat, ofNat := x.n.toUInt8 }
  let w16 : U16Out := let a := x.a16; let b := x.b16
    { add := a + b, sub := a - b, mul := a * b, div := a / b, mod := a % b, land := a &&& b,
      lor := a ||| b, xor := a ^^^ b, shl := a <<< b, shr := a >>> b, compl := ~~~a, neg := 0 - a,
      lt := a < b, le := a ≤ b, eq := a == b, toNat := a.toNat, ofNat := x.n.toUInt16 }
  let w32 : U32Out := let a := x.a32; let b := x.b32
    { add := a + b, sub := a - b, mul := a * b, div := a / b, mod := a % b, land := a &&& b,
      lor := a ||| b, xor := a ^^^ b, shl := a <<< b, shr := a >>> b, compl := ~~~a, neg := 0 - a,
      lt := a < b, le := a ≤ b, eq := a == b, toNat := a.toNat, ofNat := x.n.toUInt32 }
  let w64 : U64Out := let a := x.a64; let b := x.b64
    { add := a + b, sub := a - b, mul := a * b, div := a / b, mod := a % b, land := a &&& b,
      lor := a ||| b, xor := a ^^^ b, shl := a <<< b, shr := a >>> b, compl := ~~~a, neg := 0 - a,
      lt := a < b, le := a ≤ b, eq := a == b, toNat := a.toNat, ofNat := x.n.toUInt64 }
  { w8, w16, w32, w64,
    conv := [x.a64.toUInt8.toNat, x.a64.toUInt16.toNat, x.a64.toUInt32.toNat, x.a8.toUInt64.toNat,
      x.a32.toUInt64.toNat, x.a16.toUInt32.toNat, (x.a64 * x.a64).toNat, (x.a32 * x.a32).toNat] }

/-! ## Signed fixed-width integers (`Int8`..`Int64`, `ISize`) -/

@[leanto] structure SIn where
  a8 : Int8
  b8 : Int8
  a16 : Int16
  b16 : Int16
  a32 : Int32
  b32 : Int32
  a64 : Int64
  b64 : Int64
  n : Nat

@[leanto] structure S8Out where
  add : Int8
  sub : Int8
  mul : Int8
  div : Int8
  mod : Int8
  land : Int8
  lor : Int8
  xor : Int8
  shl : Int8
  shr : Int8
  compl : Int8
  neg : Int8
  abs : Int8
  pow : Int8
  toInt : Int
  toNat : Nat
  toU : UInt8
  lt : Bool
  le : Bool
  eq : Bool

@[leanto] structure S16Out where
  add : Int16
  sub : Int16
  mul : Int16
  div : Int16
  mod : Int16
  shl : Int16
  shr : Int16
  neg : Int16
  abs : Int16
  toInt : Int
  toNat : Nat
  toU : UInt16
  lt : Bool
  le : Bool
  eq : Bool

@[leanto] structure S32Out where
  add : Int32
  sub : Int32
  mul : Int32
  div : Int32
  mod : Int32
  shl : Int32
  shr : Int32
  neg : Int32
  abs : Int32
  toInt : Int
  toNat : Nat
  toU : UInt32
  lt : Bool
  le : Bool
  eq : Bool

@[leanto] structure S64Out where
  add : Int64
  sub : Int64
  mul : Int64
  div : Int64
  mod : Int64
  shl : Int64
  shr : Int64
  neg : Int64
  abs : Int64
  toInt : Int
  toNat : Nat
  toU : UInt64
  lt : Bool
  le : Bool
  eq : Bool

@[leanto] structure SOut where
  w8 : S8Out
  w16 : S16Out
  w32 : S32Out
  w64 : S64Out
  conv : List Nat
  toFloat : Float
  toFloat64bits : UInt64
  fromFloat : Int8

/-- `Int8..Int64` (`ISize`) operations, the sinks where the signed fixed-width
semantics differ: wraparound, truncating `/` and `%`, shifts by the amount
modulo the width, sign extension on widening, `toNat` clamping negatives, and
the `IntN.toFloat`/`Float.toIntN` conversions. -/
@[leanto] def sintProbe (x : SIn) : SOut :=
  let w8 : S8Out := let a := x.a8; let b := x.b8
    { add := a + b, sub := a - b, mul := a * b, div := a / b, mod := a % b, land := a &&& b,
      lor := a ||| b, xor := a ^^^ b, shl := a <<< b, shr := a >>> b, compl := ~~~a, neg := -a,
      abs := a.abs, pow := a ^ (x.n % 8), toInt := a.toInt, toNat := a.toNatClampNeg, toU := a.toUInt8,
      lt := a < b, le := a ≤ b, eq := a == b }
  let w16 : S16Out := let a := x.a16; let b := x.b16
    { add := a + b, sub := a - b, mul := a * b, div := a / b, mod := a % b,
      shl := a <<< b, shr := a >>> b, neg := -a, abs := a.abs, toInt := a.toInt, toNat := a.toNatClampNeg,
      toU := a.toUInt16, lt := a < b, le := a ≤ b, eq := a == b }
  let w32 : S32Out := let a := x.a32; let b := x.b32
    { add := a + b, sub := a - b, mul := a * b, div := a / b, mod := a % b,
      shl := a <<< b, shr := a >>> b, neg := -a, abs := a.abs, toInt := a.toInt, toNat := a.toNatClampNeg,
      toU := a.toUInt32, lt := a < b, le := a ≤ b, eq := a == b }
  let w64 : S64Out := let a := x.a64; let b := x.b64
    { add := a + b, sub := a - b, mul := a * b, div := a / b, mod := a % b,
      shl := a <<< b, shr := a >>> b, neg := -a, abs := a.abs, toInt := a.toInt, toNat := a.toNatClampNeg,
      toU := a.toUInt64, lt := a < b, le := a ≤ b, eq := a == b }
  { w8, w16, w32, w64,
    conv := [x.a8.toInt16.toInt.toNat, x.a16.toInt8.toInt.toNat, x.a8.toInt64.toInt.toNat,
      x.a32.toInt8.toInt.toNat, x.a64.toInt16.toInt.toNat, (x.a8.toUInt8.toNat),
      (x.a8 * x.a8).toInt.toNat, (x.a32 * x.a32).toInt.toNat],
    toFloat := x.a32.toFloat, toFloat64bits := x.a64.toFloat.toBits,
    fromFloat := Float.toInt8 x.a8.toFloat }

/-! ## Nested `Option` and `Except` -/

@[leanto] structure OptIn where
  xs : List (Option (Option Nat))
  e : Except String (Option Nat)
  o : Option (Option (Option Int))
  u : Option Unit
  d : Nat

@[leanto] structure OptOut where
  xs : List (Option (Option Nat))
  flat : List (Option Nat)
  somes : Nat
  firstSome : Option (Option (Option Nat))
  sum : Nat
  e : Except String (Option Nat)
  eMapped : Except String Nat
  eBound : Except String (Option Nat)
  eOpt : Option (Option Nat)
  o : Option (Option (Option Int))
  oJoin : Option Int
  oDepth : Nat
  u : Option Unit
  uSome : Bool

/-- `some (some n)` is `some n`. With `eOpt` and `findC` below, a shape
whose Rust clippy rejected (`question_mark`, `manual_ok_err`,
`map_identity`: audit/fuzz/REPORT.md FZ-14). -/
def flatten (o : Option (Option Nat)) : Option Nat :=
  match o with | some (some n) => some n | _ => none

@[leanto] def optProbe (x : OptIn) : OptOut :=
  let flat := x.xs.map flatten
  let eMapped := x.e.map (fun o => o.getD x.d)
  let eBound : Except String (Option Nat) := do
    let v ← x.e
    match v with
    | some n => if n > x.d then throw s!"big {n}" else pure (some (n + 1))
    | none => pure none
  { xs := x.xs, flat, somes := (flat.filter Option.isSome).length,
    firstSome := x.xs.find? (fun o => o.isSome), sum := flat.foldl (fun acc o => acc + o.getD 0) 0,
    e := x.e, eMapped, eBound, eOpt := (match x.e with | .ok v => some v | .error _ => none),
    o := x.o, oJoin := (x.o.bind id).bind id,
    oDepth := (match x.o with | none => 0 | some none => 1 | some (some none) => 2 | some (some (some _)) => 3),
    u := x.u, uSome := x.u.isSome }

/-! ## `Char` -/

@[leanto] structure CharIn where
  c : Char
  d : Char
  n : Nat

@[leanto] structure CharOut where
  toNat : Nat
  isAlpha : Bool
  isDigit : Bool
  isUpper : Bool
  isLower : Bool
  isAlphanum : Bool
  isWhitespace : Bool
  toUpper : Char
  toLower : Char
  ofNat : Char
  ofNatVal : Nat
  str : String
  len : Nat
  bytes : Nat
  lt : Bool
  le : Bool
  eq : Bool
  pair : String

@[leanto] def charProbe (x : CharIn) : CharOut :=
  let c := x.c
  let s := String.singleton c
  { toNat := c.toNat, isAlpha := c.isAlpha, isDigit := c.isDigit, isUpper := c.isUpper,
    isLower := c.isLower, isAlphanum := c.isAlphanum, isWhitespace := c.isWhitespace,
    toUpper := c.toUpper, toLower := c.toLower, ofNat := Char.ofNat x.n, ofNatVal := (Char.ofNat x.n).toNat,
    str := s, len := s.length, bytes := s.utf8ByteSize, lt := c < x.d, le := c ≤ x.d, eq := c == x.d,
    pair := (s.push x.d) ++ s }

/-! ## `String` -/

@[leanto] structure StrIn where
  s : String
  p : String
  r : String
  c : Char
  n : Nat

@[leanto] structure StrOut where
  length : Nat
  bytes : Nat
  push : String
  append : String
  chars : List Char
  rev : String
  splitOn : List String
  replace : String
  startsWith : Bool
  endsWith : Bool
  contains : Bool
  containsStr : Bool
  isPrefixOf : Bool
  take : String
  drop : String
  takeEnd : String
  dropEnd : String
  join : String
  lt : Bool
  le : Bool
  eq : Bool
  cmp : Ordering
  toNatOpt : Option Nat
  toIntOpt : Option Int
  trim : String
  front : Char
  back : Char
  get : Char
  findC : Option Nat

@[leanto] def strProbe (x : StrIn) : StrOut :=
  let s := x.s
  { length := s.length, bytes := s.utf8ByteSize, push := s.push x.c, append := s ++ x.p,
    chars := s.toList, rev := String.ofList s.toList.reverse, splitOn := s.splitOn x.p,
    replace := s.replace x.p x.r, startsWith := s.startsWith x.p, endsWith := s.endsWith x.p,
    contains := s.contains x.c, containsStr := s.contains x.p, isPrefixOf := x.p.isPrefixOf s,
    take := (s.take x.n).copy, drop := (s.drop x.n).copy, takeEnd := (s.takeEnd x.n).copy,
    dropEnd := (s.dropEnd x.n).copy, 
    join := x.r.intercalate [s, x.p, s], lt := s < x.p, le := s ≤ x.p, eq := s == x.p, cmp := compare s x.p,
    toNatOpt := s.toNat?, toIntOpt := s.toInt?, trim := s.trimAscii.copy, front := s.front, back := s.back,
    get := String.Pos.Raw.get s ⟨x.n⟩, findC := (s.find? x.c).map (·.offset.byteIdx) }

/-! ## Lean's string functions through `Fixtures.Strs`, `Fixtures.StrPos`
and `Fixtures.Cases` (every byte offset, slices, patterns) -/

@[leanto] structure OpIn where
  op : String
  s : String
  p : String
  r : String
  n : Nat

/-- A probe's text output. -/
@[leanto] structure Text where
  text : String

@[leanto] def strsProbe (x : OpIn) : Text :=
  .mk <| Fixtures.Strs.runStrs x.op s!"{x.s}|{x.p}|{x.r}|{x.n}"

@[leanto] def posProbe (x : OpIn) : Text :=
  .mk <| Fixtures.StrPos.runPos x.op s!"{x.s}|{x.p}|{x.n}"

@[leanto] def casesProbe (x : OpIn) : Text :=
  .mk <| Fixtures.Cases.run x.op x.s

/-! ## `List` and `Array` at boundary indices -/

@[leanto] structure ListIn where
  xs : List Nat
  ys : Array Int
  i : Nat
  j : Nat
  v : Nat

@[leanto] structure ListOut where
  getOpt : Option Nat
  getD : Nat
  set : List Nat
  take : List Nat
  drop : List Nat
  extract : List Nat
  eraseIdx : List Nat
  insertIdx : List Nat
  rev : List Nat
  twice : List Nat
  zip : List (Nat × Int)
  headOpt : Option Nat
  lastOpt : Option Nat
  evens : List Nat
  sum : Nat
  replicate : List Nat
  range : List Nat
  contains : Bool
  idx : Option Nat
  erase : List Nat
  sorted : List Nat
  rotate : List Nat
  aGetOpt : Option Int
  aPush : Array Int
  aPop : Array Int
  aSet : Array Int
  aModify : Array Int
  aBackOpt : Option Int
  aExtract : Array Int
  aErase : Array Int
  aRev : Array Int
  aAppend : Array Int
  aSum : Int
  aFilter : Array Int
  aSize : Nat

@[leanto] def listProbe (x : ListIn) : ListOut :=
  let xs := x.xs
  let ys := x.ys
  let i := x.i
  let j := x.j
  let v := x.v
  { getOpt := xs[i]?, getD := xs.getD i 7, set := xs.set i v, take := xs.take i, drop := xs.drop i,
    extract := xs.extract i j, eraseIdx := xs.eraseIdx i,
    insertIdx := if i ≤ xs.length then xs.insertIdx i v else xs, rev := xs.reverse, twice := xs ++ xs,
    zip := xs.zip ys.toList, headOpt := xs.head?, lastOpt := xs.getLast?, evens := xs.filter (· % 2 == 0),
    sum := xs.foldl (· + ·) 0, replicate := List.replicate (i % 20) v, range := List.range (j % 20),
    contains := xs.contains v, idx := xs.idxOf? v, erase := xs.erase v, sorted := xs.mergeSort (· ≤ ·),
    rotate := xs.rotateLeft i,
    aGetOpt := ys[i]?, aPush := ys.push (v : Int), aPop := ys.extract 0 (ys.size - 1), aSet := ys.setIfInBounds i (v : Int),
    aModify := ys.modify i (· * 2 - 1), aBackOpt := ys.back?, aExtract := ys.extract i j,
    aErase := ys.eraseIdxIfInBounds i,
    aRev := ys.reverse,
    aAppend := ys ++ ys, aSum := ys.foldl (· + ·) 0, aFilter := ys.filter (· < 0), aSize := ys.size }

/-! ## `HashMap` and `HashSet` with compound keys -/

@[leanto] structure Key where
  s : String
  n : Int
  deriving BEq, Hashable

@[leanto] inductive MapOp where
  | insert (k : Key) (v : Nat)
  | erase (k : Key)
  | get (k : Key)
  | alter (k : Key) (d : Nat)
  | insertIfNew (k : Key) (v : Nat)
  | pair (s : String) (n : Nat)

@[leanto] structure MapIn where
  ops : List MapOp

@[leanto] structure MapOut where
  m : HashMap Key Nat
  pairs : HashMap (String × Nat) Nat
  keys : HashSet Key
  strs : HashSet String
  gets : List (Option Nat)
  size : Nat
  snapshot : HashMap Key Nat

structure MapSt where
  m : HashMap Key Nat
  pairs : HashMap (String × Nat) Nat
  keys : HashSet Key
  strs : HashSet String
  gets : List (Option Nat)
  snapshot : HashMap Key Nat

def mapStep (st : MapSt) (op : MapOp) : MapSt :=
  match op with
  | .insert k v => { st with m := st.m.insert k v, keys := st.keys.insert k, strs := st.strs.insert k.s }
  | .erase k => { st with m := st.m.erase k, keys := st.keys.erase k, snapshot := st.m }
  | .get k => { st with gets := st.gets ++ [st.m.get? k, (st.pairs.get? (k.s, k.n.toNat))] }
  | .alter k d => { st with m := st.m.alter k (fun o => match o with
      | some x => if x == d then none else some (x + d)
      | none => some d) }
  | .insertIfNew k v => { st with m := st.m.insertIfNew k v, strs := st.strs.erase k.s }
  | .pair s n => { st with pairs := st.pairs.insert (s, n) (st.pairs.getD (s, n) 0 + 1) }

@[leanto] def mapProbe (x : MapIn) : MapOut :=
  let st := x.ops.foldl mapStep { m := {}, pairs := {}, keys := {}, strs := {}, gets := [], snapshot := {} }
  { m := st.m, pairs := st.pairs, keys := st.keys, strs := st.strs, gets := st.gets, size := st.m.size,
    snapshot := st.snapshot }

/-! ## Updates of values that are also held elsewhere

A small machine runs a script of opcodes over arrays, lists, strings and a
map, keeping old versions in lists, captured by closures, appended to
themselves. Lean updates in place only what nothing else holds; the
generated code must give the same values whatever it shares. -/

@[leanto] structure Mach where
  cur : Array Nat
  kept : List (Array Nat)
  xs : List Nat
  s : String
  strs : List String
  m : HashMap Nat Nat
  maps : List (HashMap Nat Nat)
  log : List Nat

@[leanto] structure AliasIn where
  start : Array Nat
  s : String
  script : List Nat

@[leanto_cost_lint "fuzzer step: deliberately stresses sharing and doubling operations at bounded sizes"] def machStep (st : Mach) (op : Nat) : Mach :=
  let x := op / 16
  match op % 16 with
  | 0 => { st with cur := st.cur.push x }
  | 1 => { st with kept := st.cur :: st.kept }
  | 2 => { st with cur := st.cur ++ st.cur }
  | 3 => { st with cur := st.cur.setIfInBounds (x % (st.cur.size + 1)) x }
  | 4 =>
    let old := st.cur
    let f := fun (_ : Unit) => old.size + old.foldl (· + ·) 0
    let cur := st.cur.push 1
    { st with cur, log := f () :: (cur.size :: st.log) }
  | 5 => { st with s := st.s ++ st.s }
  | 6 => { st with strs := st.s :: st.strs, s := st.s.push (Char.ofNat (97 + x % 26)) }
  | 7 => { st with cur := (st.kept.headD #[]).push x }
  | 8 => { st with m := st.m.insert x st.cur.size, maps := st.m :: st.maps }
  | 9 => { st with kept := st.kept.map (·.push x) }
  | 10 => { st with cur := st.cur.extract 0 (st.cur.size - 1), xs := st.xs ++ st.cur.toList }
  | 11 => { st with cur := st.cur.modify (x % (st.cur.size + 1)) (· + 1) }
  | 12 => { st with xs := x :: st.xs, kept := st.xs.toArray :: st.kept }
  | 13 => { st with m := st.m.erase x, maps := st.maps.map (·.insert x 0) }
  | 14 =>
    let a := st.cur
    let b := a.set! 0 x
    { st with cur := b ++ a, kept := a :: b :: st.kept }
  | _ => { st with s := st.strs.foldl (· ++ ·) st.s, strs := st.strs ++ [st.s] }

@[leanto] def aliasProbe (x : AliasIn) : Mach :=
  x.script.foldl machStep { cur := x.start, kept := [x.start], xs := [], s := x.s, strs := [], m := {}, maps := [], log := [] }

/-! ## Codecs: every kind of field, round trip and malformed input -/

@[leanto] inductive Shape where
  | circle (r : Nat)
  | rect (w : Nat) (h : Int)
  | named (tag : String) (inner : Option Shape)
  | dot

@[leanto] inductive Color where
  | red | green | blue

@[leanto] inductive Tree where
  | leaf
  | node (l : Tree) (v : Int) (r : Tree)

@[leanto] structure Rec where
  n : Nat
  i : Int
  u8 : UInt8
  u16 : UInt16
  u32 : UInt32
  u64 : UInt64
  b : Bool
  s : String
  c : Char
  u : Unit
  on : Option Nat
  oon : Option (Option Nat)
  ou : Option Unit
  e : Except String Nat
  l : List Int
  a : Array String
  p : Nat × String × Bool
  m : HashMap String Nat
  hs : HashSet Nat
  shape : Shape
  color : Color
  tree : Tree
  tag : String

@[leanto] def echoRec (r : Rec) : Rec := r

@[leanto] structure TreeIn where
  t : Tree

@[leanto] def echoTree (x : TreeIn) : TreeIn := x

def Tree.size : Tree → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

def Tree.sum : Tree → Int
  | .leaf => 0
  | .node l v r => l.sum + v + r.sum

@[leanto] structure TreeStats where
  size : Nat
  sum : Int

@[leanto] def treeSummary (x : TreeIn) : TreeStats := { size := x.t.size, sum := x.t.sum }

end Fixtures.Fuzz
