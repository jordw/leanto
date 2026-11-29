import Leanto
import Std.Data.HashSet

/-!
# Semantics every runtime must preserve (docs/design.md §3.4)

One fixture for the edge cases of Lean semantics and for the code shapes some
backends print specially. Expected values are Lean's own results, computed by
`tests/vectors/Semantics.lean` into `tests/vectors/semantics.json`, which every
language's test suite replays against its generated code.

- `Nat`: subtraction truncates, division and modulo by zero are 0, shifts by
  any amount, values beyond 64 bits (where runtimes switch to big integers).
- `Int`: Euclidean `/` and `%` (the remainder is never negative), by zero.
- `UInt8/16/32/64`: wrapping arithmetic, shifts modulo the width, unsigned
  compares and division above 2^63 (Java: `long`), `ofNat` truncation, `==`
  on values read back from lists (boxed in Java, beyond the small-value cache).
- `String.length` counts code points.
- Shapes: a `match` on an enum feeding a join point, simultaneous assignment
  (parameters swapped in a loop), and closures created in loops (each keeps
  its own iteration's values; Python's late binding).

Merged from the former Examples.Edge, Examples.EdgeClosures and the runtime
vectors of tests/vectors/NumberEdges.lean and tests/vectors/Semantics.lean.
-/

namespace Fixtures.Semantics

/-! ## `Nat` and `Int` -/

@[leanto] def natArith (a b : Nat) : Nat × Nat × Nat × Nat × Nat := (a + b, a - b, a * b, a / b, a % b)

@[leanto] def natCmp (a b : Nat) : Bool × Bool × Nat × Nat := (a < b, a ≤ b, max a b, min a b)

@[leanto] def natShifts (a k : Nat) : Nat × Nat := (a >>> k, a <<< k)

@[leanto] def natBits (a b : Nat) : Nat × Nat × Nat := (a &&& b, a ||| b, a ^^^ b)

/-- `0 ^ 0 = 1`; values past 64 bits. -/
@[leanto] def natPow (a k : Nat) : Nat × Nat := (a ^ k, 2 ^ k * a ^ 2 + 1)

@[leanto] def intArith (a b : Int) : Int × Int × Int × Int × Int := (a + b, a - b, a * b, a / b, a % b)

@[leanto] def intCmp (a b : Int) : Bool × Bool := (a < b, a ≤ b)

@[leanto] def intUnary (a : Int) : Int × Nat × Nat := (-a, a.toNat, a.natAbs)

/-! ## Fixed-width integers -/

@[leanto] def u8Arith (a b : UInt8) : UInt8 × UInt8 × UInt8 × UInt8 × UInt8 := (a + b, a - b, a * b, a / b, a % b)

@[leanto] def u8Bits (a b : UInt8) : UInt8 × UInt8 × UInt8 × UInt8 × UInt8 :=
  (a &&& b, a ||| b, a ^^^ b, a <<< b, a >>> b)

@[leanto] def u8Cmp (a b : UInt8) : Bool × Bool := (a < b, a ≤ b)

@[leanto] def u8Unary (a : UInt8) : UInt8 × Nat := (~~~a, a.toNat)

@[leanto] def u8OfNat (n : Nat) : UInt8 := n.toUInt8

@[leanto] def u16Arith (a b : UInt16) : UInt16 × UInt16 × UInt16 × UInt16 × UInt16 := (a + b, a - b, a * b, a / b, a % b)

@[leanto] def u16Bits (a b : UInt16) : UInt16 × UInt16 × UInt16 × UInt16 × UInt16 :=
  (a &&& b, a ||| b, a ^^^ b, a <<< b, a >>> b)

@[leanto] def u16Cmp (a b : UInt16) : Bool × Bool := (a < b, a ≤ b)

@[leanto] def u16Unary (a : UInt16) : UInt16 × Nat := (~~~a, a.toNat)

@[leanto] def u16OfNat (n : Nat) : UInt16 := n.toUInt16

@[leanto] def u32Arith (a b : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 := (a + b, a - b, a * b, a / b, a % b)

@[leanto] def u32Bits (a b : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
  (a &&& b, a ||| b, a ^^^ b, a <<< b, a >>> b)

@[leanto] def u32Cmp (a b : UInt32) : Bool × Bool := (a < b, a ≤ b)

@[leanto] def u32Unary (a : UInt32) : UInt32 × Nat := (~~~a, a.toNat)

@[leanto] def u32OfNat (n : Nat) : UInt32 := n.toUInt32

@[leanto] def u64Arith (a b : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 := (a + b, a - b, a * b, a / b, a % b)

@[leanto] def u64Bits (a b : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  (a &&& b, a ||| b, a ^^^ b, a <<< b, a >>> b)

@[leanto] def u64Cmp (a b : UInt64) : Bool × Bool := (a < b, a ≤ b)

@[leanto] def u64Unary (a : UInt64) : UInt64 × Nat := (~~~a, a.toNat)

@[leanto] def u64OfNat (n : Nat) : UInt64 := n.toUInt64

/-- `==` on values read back from lists (boxed in Java), beyond the small-value cache. -/
@[leanto] def u64PairsEq (xs ys : List UInt64) : List Bool := List.zipWith (fun a b => a == b) xs ys

/-! ## Strings -/

@[leanto] def strLen (s : String) : Nat := s.length

/-! ## Characters

`Char` is a Unicode scalar value (a code point, never a UTF-16 unit or a
byte). Strings are mapped as whole-string operations, never through
`String.Pos` (UTF-8 byte offsets). -/

@[leanto] def strChars (s : String) : List Char := s.toList

@[leanto] def strOfChars (cs : List Char) : String := String.mk cs

@[leanto] def charCode (c : Char) : Nat := c.toNat

/-- Not a scalar value (a surrogate, past U+10FFFF): `'\0'`. -/
@[leanto] def charOfNat (n : Nat) : Char := Char.ofNat n

@[leanto] def charCmp (a b : Char) : Bool × Bool × Bool := (a < b, a ≤ b, a == b)

/-- Comparisons with literals: `'\uE000'` sorts below astral characters
(UTF-16 compares them the other way round). -/
@[leanto] def charVsLits (c : Char) : Bool × Bool × Bool := ('0' ≤ c ∧ c ≤ '9', c < '\uE000', '𝄞' ≤ c)

@[leanto] def charClass (c : Char) : Bool × Bool × Bool × Bool × Bool × Bool :=
  (c.isDigit, c.isAlpha, c.isUpper, c.isLower, c.isWhitespace, c.isAlphanum)

/-- ASCII only, as in Lean (`'é'.toUpper = 'é'`). -/
@[leanto] def charCase (c : Char) : Char × Char × Nat := (c.toUpper, c.toLower, c.val.toNat)

@[leanto] def strPush (s : String) (c : Char) : String × String := (s.push c, String.singleton c)

@[leanto] def strSplitOn (s sep : String) : List String := s.splitOn sep

@[leanto] def strUpper (s : String) : String := String.mk (s.toList.map Char.toUpper)

/-- Lists of characters: membership, equality, reversal. -/
@[leanto] def charsOps (s : String) (c : Char) : Bool × Bool × List Char :=
  let cs := s.toList
  (cs.contains c, cs == cs.reverse, cs.filter (· != c))

/-! ## `panic!` and the `!` accessors

Lean prints the message and goes on with the type's `default` (`Inhabited`);
the generated code does the same (the message goes to stderr). -/

@[leanto] def bangs (xs : List Nat) (i : Nat) : Nat × Nat × Nat := (xs[i]!, xs.head!, xs.getLast!)

@[leanto] def arrBang (a : Array String) (i : Nat) : String := a[i]!

@[leanto] def optBang (o : Option Int) : Int := o.get!

@[leanto] def panicStr (n : Nat) : String := if n = 0 then panic! "zero" else toString n

@[leanto] def panicTail : List Nat → List Nat
  | [] => panic! "empty"
  | _ :: t => t

@[leanto] def panicChar (s : String) : Char :=
  match s.toList with
  | [] => panic "no first character"
  | c :: _ => c

/-! ## `Std.HashSet`

A map to `Unit` in the generated code: membership, size and removal, never
the order of the elements. -/

@[leanto] def setOps (xs ys : List Int) : Nat × Bool × List Bool :=
  let s := xs.foldl (fun s x => s.insert x) (Std.HashSet.emptyWithCapacity : Std.HashSet Int)
  let t := ys.foldl (fun s y => s.erase y) s
  (t.size, t.isEmpty, (xs ++ ys).map fun x => t.contains x)

/-- A do-block (lowered from Lean's specialised LCNF), over `Char`s. -/
@[leanto] def distinctChars (s : String) : Nat × Bool := Id.run do
  let mut seen : Std.HashSet Char := {}
  for c in s.toList do
    seen := seen.insert c
  return (seen.size, seen.contains 'a')

/-! ## Set and map algebra

The order-independent `Std.HashSet`/`HashMap` operations: union, intersection,
difference, `filter`, `all`, `any`, `==`, `ofList` and `insertMany`. Results
are read back through `contains`/`get?` on probe keys and `size`, never in
the table's own order. -/

/-- `(size, membership of each probe)`: a set observed without its order. -/
def observe (probe : List Int) (u : Std.HashSet Int) : Nat × List Bool :=
  (u.size, probe.map u.contains)

@[leanto] def setAlgebra (xs ys : List Int) :
    List (Nat × List Bool) × Bool × Bool × Bool × Bool × Bool :=
  let s := Std.HashSet.ofList xs
  let t : Std.HashSet Int := ({} : Std.HashSet Int).insertMany ys
  let probe := xs ++ ys ++ [0, 1]
  ([observe probe (s ∪ t), observe probe (s ∩ t), observe probe (s \ t),
    observe probe (s.filter (· % 2 == 0)), observe probe (t.insertMany xs.toArray),
    observe probe (Std.HashSet.ofArray ys.toArray)],
   s.all (· > 0), s.any t.contains, s == t, (s ∪ t) == (t ∪ s), (s \ t).isEmpty)

/-- `(size, value at each probe key)`: a map observed without its order. On a
key in both maps, `∪` keeps the second map's value and `∩` the first's;
`ofList` and `insertMany` keep the last value. -/
def observeMap (probe : List Int) (u : Std.HashMap Int Nat) : Nat × List (Option Nat) :=
  (u.size, probe.map u.get?)

@[leanto] def mapAlgebra (xs ys : List (Int × Nat)) : List (Nat × List (Option Nat)) × Bool × Bool :=
  let m := Std.HashMap.ofList xs
  let n := ({} : Std.HashMap Int Nat).insertMany ys
  let probe := xs.map (·.1) ++ ys.map (·.1) ++ [0, 1]
  ([observeMap probe (m ∪ n), observeMap probe (m ∩ n), observeMap probe (m \ n),
    observeMap probe (m.filter fun k v => k % 2 == 0 || v > 5), observeMap probe (n.insertMany xs.toArray)],
   m.all fun k v => k ≥ 0 && v > 0, m.any fun k v => n.get? k == some v)

/-! ### Structures, pairs and enums as keys

Compared by value in every target, whatever object holds them: the probes
below are built afresh, and equal points are inserted twice. -/

@[leanto] structure Pt where
  x : Int
  y : Nat
  deriving BEq, Hashable

@[leanto] inductive Suit where
  | hearts | spades
  deriving BEq, Hashable

@[leanto] def valueKeys (ps : List (Int × Nat)) (qs : List (String × Nat)) :
    List Bool × Nat × Nat × List Nat × Bool × Nat :=
  let pts : Std.HashSet Pt := Std.HashSet.ofList (ps.map fun (x, y) => ⟨x, y⟩)
  let pairs : Std.HashSet (String × Nat) := Std.HashSet.ofList qs
  let pairs2 := pairs.erase ("a", 1)
  let m : Std.HashMap (String × Nat) Nat := qs.foldl (fun m q => m.insert q (q.2 + 1)) {}
  let m := m.erase ("b", 2)
  let suits : Std.HashMap Suit Nat := (({} : Std.HashMap Suit Nat).insert .hearts 1).insert .spades 2
  let suits := suits.insert .hearts 3
  (ps.map (fun (x, y) => pts.contains ⟨x, y⟩) ++ ps.map (fun (x, y) => pts.contains ⟨x, y + 1⟩) ++
     qs.map (pairs2.contains ·),
   pts.size, (pairs ∪ pairs2).size, qs.map (m.getD · 0) ++ [suits.getD .hearts 0, suits.getD .spades 0],
   pairs2 == pairs, (pts.filter (·.x > 0)).size)

/-! ### Iteration whose order cannot matter

`toList`, `keys`, `values` whose result only reaches `HashSet.ofList`,
`length`, `any`, `all` or `contains`, possibly through `map` and `filter`. -/

@[leanto] def orderFree (xs : List Int) (ps : List (String × Nat)) :
    Nat × Bool × Bool × List Bool × Nat × Nat × Bool :=
  let s := Std.HashSet.ofList xs
  let m : Std.HashMap String Nat := Std.HashMap.ofList ps
  let doubled := Std.HashSet.ofList (s.toList.map (· * 2))
  let big := Std.HashSet.ofList ((m.toList.filter (·.2 > 1)).map (·.1))
  (s.toList.length, s.toList.any (· > 3), m.values.all (· > 0),
   (xs ++ [0, 2, 4, 8]).map doubled.contains, big.size, (Std.HashSet.ofList m.keys).size,
   m.keys.contains "b")

/-! ## Library functions mapped natively

Written over `Id` monads (`Array.mapIdxM`) or with `Type u` arguments
(`Array.foldr`, behind `List.foldrTR`) in Lean's library. -/

/-- Order-sensitive folds from the right (`Nat` subtraction truncates). -/
@[leanto] def foldrOps (xs : List Nat) : List Nat × Nat :=
  (xs.foldr (fun x acc => acc ++ [x]) [], xs.foldr (fun x acc => x - acc) 0)

@[leanto] def idxOps (a : Array Int) : Array Int × List (Int × Nat) × Array (Int × Nat) × List Nat :=
  (a.mapIdx (fun i x => x * i), a.toList.zipIdx, a.zipIdx 5, a.toList.mapIdx fun i _ => i * i)

/-! ## Code shapes -/

@[leanto] inductive Color where
  | red | green | blue

/-- A `match` on an enum whose arms meet in a join point. -/
@[leanto] def pick (c : Color) (n : Nat) : Nat :=
  let k := match c with
    | .red => n + 1
    | .green => n * 2
    | .blue => n + 7
  k * k + k

/-- Parameters swapped on each iteration: a simultaneous assignment. -/
@[leanto] def swapLoop : Nat → Nat → Nat → Nat × Nat
  | 0, a, b => (a, b)
  | n + 1, a, b => swapLoop n b (a + 1)

/-- Lambdas that capture a loop variable. -/
@[leanto] def captureLoop (xs : List Nat) : Nat := Id.run do
  let mut acc := 1
  for x in xs do
    acc := (xs.map fun y => y * acc + x).foldl (· + ·) 0
  return acc

/-- Closures built in a loop, each capturing the loop's state at its iteration. -/
@[leanto] def closures (xs : List Nat) : List Nat := Id.run do
  let mut acc := 0
  let mut fs : List (Nat → Nat) := []
  for x in xs do
    acc := acc + x
    fs := (fun y => y * 10 + acc) :: fs
  return fs.map (· 1)

/-- A closure capturing the loop state itself. -/
@[leanto] def selfRefs (xs : List Nat) : List Nat := Id.run do
  let mut fs : List (Nat → Nat) := []
  for x in xs do
    fs := (fun y => y + x * (fs.map (· 0)).length) :: fs
  return fs.map (· 1)

/-- A loop (self tail call over a list) whose closures capture the head of
their own iteration: each must keep its own `x`. -/
@[leanto] def addersOf : List Nat → List (Nat → Nat) → List (Nat → Nat)
  | [], acc => acc
  | x :: xs, acc => addersOf xs ((fun y => y + x) :: acc)

/-- The same with a closure whose body is more than one expression. -/
@[leanto] def pickersOf : List Nat → List (Nat → Nat) → List (Nat → Nat)
  | [], acc => acc
  | x :: xs, acc =>
    let k := x * 2
    pickersOf xs ((fun y => if y < x then k else y + k) :: acc)

@[leanto] def applyAll (fs : List (Nat → Nat)) (y : Nat) : List Nat := fs.map (· y)

/-- `addersOf` and `pickersOf` applied, so the vectors can call them. -/
@[leanto] def adders (xs : List Nat) (y : Nat) : List Nat := applyAll (addersOf xs []) y

@[leanto] def pickers (xs : List Nat) (y : Nat) : List Nat := applyAll (pickersOf xs []) y

end Fixtures.Semantics
