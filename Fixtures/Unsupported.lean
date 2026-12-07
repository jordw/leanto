import Leanto import Leanto.Backend.Java
import Std.Data.HashSet
import Std.Data.HashMap

/-! Constructs leanto does not support yet. `tests/errors/` snapshots the
located errors `leanto dump-ir` gives; `#guard_msgs` checks the same errors as
`@[leanto]` reports them while Lean elaborates this file (`Leanto.Check`). -/

namespace Fixtures.Unsupported

/-- Higher-order, `Option`, `Except`. -/
@[leanto] def findPrice (items : List (String × Nat)) (sku : String) : Except String Nat :=
  match items.find? (fun p => p.1 == sku) with
  | some (_, c) => .ok c
  | none => .error s!"unknown sku {sku}"

/-- A type with a value parameter (`Fin n` and `Vector α n` are supported:
their bounds are proofs; here the value shapes the data). -/
structure Sized (n : Nat) where
  xs : List Nat

/--
error: type depends on a value (dependent types are not supported)
  in `Fixtures.Unsupported.sizedLen`
-/
#guard_msgs in
@[leanto] def sizedLen {n : Nat} (s : Sized n) : Nat := s.xs.length + n

/-- `Except` do-block with `for`/`let mut`/`throw` (M3 preview). -/
@[leanto] def checkAll (xs : List Nat) : Except String Nat := do
  let mut acc := 0
  for x in xs do
    if x == 0 then throw "zero"
    acc := acc + x
  return acc

/-- Polymorphic recursion through `Option`: each call is at a deeper
`Option`, and TypeScript, Ruby and Python need a copy per depth. -/
def optionDepth : Nat → α → Nat
  | 0, _ => 0
  | n + 1, a => optionDepth n (some a) + 1

/--
error: calling `Fixtures.Unsupported.optionDepth` with a type argument nesting more than 8 `Option`s is not supported: in TypeScript, Ruby and Python each depth of nested `Option` needs its own copy of `Fixtures.Unsupported.optionDepth`, and a function that calls itself at a deeper `Option` (polymorphic recursion) would need one for every depth
  in `Fixtures.Unsupported.optionDepth._boxed.OptionOptionOptionOptionOptionOptionOptionOptionT`, needed by `Fixtures.Unsupported.deepOptions`
-/
#guard_msgs in
@[leanto] def deepOptions (n : Nat) : Nat := optionDepth n 0

/--
error: `for` over a `Subarray` (`arr[a:b]`) is not supported yet: loop over `arr.extract a b` instead
  in `Fixtures.Unsupported.sumSlice`
-/
#guard_msgs in
@[leanto] def sumSlice (xs : Array Nat) (a b : Nat) : Nat := Id.run do
  let mut acc := 0
  for x in xs[a:b] do
    acc := acc + x
  return acc

/--
error: `Std.HashMap.toList` is not supported: its result depends on the order of the map's entries, which comes from Lean's hash table layout. Iterate over a list of the keys instead (e.g. `peers.map (m.getD · d)`), or only use the list in ways that ignore its order (`HashSet.ofList (m.keys.map f)`, `length`, `any`, `all`, `contains`)
  in `Fixtures.Unsupported.mapEntries`
-/
#guard_msgs in
/-- The order of a hash map's entries comes from Lean's bucket layout. -/
@[leanto] def mapEntries (m : Std.HashMap Nat Nat) : List (Nat × Nat) := m.toList

/--
error: `Std.HashSet.toList` is not supported: its result depends on the order of the entries, which comes from Lean's hash table layout (not reproduced by the generated code). Keep a list of the keys alongside the map or set instead
  in `Fixtures.Unsupported.setElems`
-/
#guard_msgs in
/-- Likewise the order of a hash set's elements, even through a do-block. -/
@[leanto] def setElems (xs : List Nat) : List Nat := Id.run do
  let mut s : Std.HashSet Nat := {}
  for x in xs do s := s.insert x
  return s.toList

structure Key where
  a : List Nat
  deriving BEq, Hashable

/--
error: `Std.HashMap` with keys of type `Fixtures.Unsupported.Key` is not supported yet: generated maps compare keys by value, so keys must be `Nat`, `Int`, `String`, `Char`, `Bool`, `UIntN`, or pairs, structures and enums of those
  in `Fixtures.Unsupported.keyed`
-/
#guard_msgs in
/-- Generated maps compare keys by value: builtin key types, and pairs,
structures and enums of them (not lists). -/
@[leanto] def keyed (m : Std.HashMap Key Nat) : Nat := m.size

/-- Not tagged: the error is reported at the `@[leanto]` declaration that reaches it. -/
def entriesOf (m : Std.HashMap Nat Nat) : List (Nat × Nat) := m.toList

/--
error: `Std.HashMap.toList` is not supported: its result depends on the order of the map's entries, which comes from Lean's hash table layout. Iterate over a list of the keys instead (e.g. `peers.map (m.getD · d)`), or only use the list in ways that ignore its order (`HashSet.ofList (m.keys.map f)`, `length`, `any`, `all`, `contains`)
  in `Fixtures.Unsupported.entriesOf`, needed by `Fixtures.Unsupported.viaHelper`
-/
#guard_msgs in
@[leanto] def viaHelper (m : Std.HashMap Nat Nat) : Nat := (entriesOf m).length

/-- A function is checked once per file: a second user of `entriesOf` gets no second error. -/
@[leanto] def viaHelperAgain (m : Std.HashMap Nat Nat) : Nat := (entriesOf m).length + 1

/--
warning: `for` over a `Subarray` (`arr[a:b]`) is not supported yet: loop over `arr.extract a b` instead
  in `Fixtures.Unsupported.sliceWarn`
-/
#guard_msgs in
set_option leanto.check.warn true in
/-- `leanto.check.warn`: report warnings instead of errors. -/
@[leanto] def sliceWarn (xs : Array String) : Nat := Id.run do
  let mut n := 0
  for x in xs[1:] do
    n := n + x.length
  return n

/-- Field and constructor names that would collide in generated code. -/
structure Primes where
  a' : Nat
  a_ : Nat

/--
error: fields of `Fixtures.Unsupported.Primes`: `a'` and `a_` would both be named `a_` in generated code; rename one of them
  in `Fixtures.Unsupported.primesSum`
-/
#guard_msgs in
@[leanto] def primesSum (p : Primes) : Nat := p.a' + 2 * p.a_

inductive PrimeCtors where
  | x' | x_

/--
error: constructors of `Fixtures.Unsupported.PrimeCtors`: `x'` and `x_` would both be named `x_` in generated code; rename one of them
  in `Fixtures.Unsupported.isX`
-/
#guard_msgs in
@[leanto] def isX (c : PrimeCtors) : Bool := match c with | .x' => true | .x_ => false

/--
error: fields of `Fixtures.Unsupported.CaseFields`: `fooBar` and `foo_bar` differ only in case or underscores, which generated Ruby, Python, Rust and Go names do not keep apart; rename one of them
  in `Fixtures.Unsupported.CaseFields`
-/
#guard_msgs in
@[leanto] structure CaseFields where
  fooBar : Nat
  foo_bar : Nat

#guard_msgs in
set_option leanto.check false in
/-- `leanto.check false`: no check here (`leanto gen` still fails). -/
@[leanto] def unchecked {n : Nat} (s : Sized n) : Nat := s.xs.length

/-- A hand-written `BEq` that ignores a field (like a semver build tag):
generated sets compare keys field by field, so they would count `a` and `b`
as two elements where Lean counts one. -/
structure Release where
  major : Nat
  build : String
  deriving Hashable

instance : BEq Release := ⟨fun a b => a.major == b.major⟩

/--
error: `Std.HashSet.ofList` with keys of type `Fixtures.Unsupported.Release` is not supported: its `BEq` instance `Fixtures.Unsupported.instBEqRelease` is not equality by value (generated maps and sets compare keys field by field, like `deriving BEq` or `deriving DecidableEq`). Derive the instance, or key the map by a value that keeps only the fields that matter
  in `Fixtures.Unsupported.releases`
-/
#guard_msgs in
@[leanto] def releases (xs : List Release) : Nat := (Std.HashSet.ofList xs).size

/--
error: `Std.HashSet.ofList` with keys of type `Nat` is not supported: its `BEq` instance (a hand-written `BEq.mk …`) is not equality by value (generated maps and sets compare keys field by field, like `deriving BEq` or `deriving DecidableEq`). Derive the instance, or key the map by a value that keeps only the fields that matter
  in `Fixtures.Unsupported.anyMajor`
-/
#guard_msgs in
/-- The same through an instance passed explicitly. -/
@[leanto] def anyMajor (xs : List Nat) : Nat := (@Std.HashSet.ofList Nat ⟨fun _ _ => true⟩ _ xs).size

/-! The same keys in a table that only lives in a local, built from `∅` or
`emptyWithCapacity` (W1, audit/java/REPORT.md): no signature or `ofList`
names its type, and Lean's stored code builds the instance into the table
operations' specialisations, so the keys are checked on every operation. -/

/--
error: `Std.HashMap.insert` with keys of type `Fixtures.Unsupported.Release` is not supported: its `BEq` instance `Fixtures.Unsupported.instBEqRelease` is not equality by value (generated maps and sets compare keys field by field, like `deriving BEq` or `deriving DecidableEq`). Derive the instance, or key the map by a value that keeps only the fields that matter
  in `Fixtures.Unsupported.localGet`
-/
#guard_msgs in
@[leanto] def localGet (a b : Release) : Option Nat := ((∅ : Std.HashMap Release Nat).insert a 1)[b]?

/--
error: `Std.HashMap.emptyWithCapacity` with keys of type `Fixtures.Unsupported.Release` is not supported: its `BEq` instance `Fixtures.Unsupported.instBEqRelease` is not equality by value (generated maps and sets compare keys field by field, like `deriving BEq` or `deriving DecidableEq`). Derive the instance, or key the map by a value that keeps only the fields that matter
  in `Fixtures.Unsupported.localCapacity`
-/
#guard_msgs in
@[leanto] def localCapacity (a b : Release) : Bool :=
  ((Std.HashMap.emptyWithCapacity 8 : Std.HashMap Release Nat).insert a 1).contains b

/--
error: `Std.HashMap.insert` with keys of type `Fixtures.Unsupported.Release` is not supported: its `BEq` instance `Fixtures.Unsupported.instBEqRelease` is not equality by value (generated maps and sets compare keys field by field, like `deriving BEq` or `deriving DecidableEq`). Derive the instance, or key the map by a value that keeps only the fields that matter
  in `Fixtures.Unsupported.localGetD`
-/
#guard_msgs in
@[leanto] def localGetD (a b : Release) : Nat := ((∅ : Std.HashMap Release Nat).insert a 1).getD b 0

/--
error: `Std.HashMap.insert` with keys of type `Fixtures.Unsupported.Release` is not supported: its `BEq` instance `Fixtures.Unsupported.instBEqRelease` is not equality by value (generated maps and sets compare keys field by field, like `deriving BEq` or `deriving DecidableEq`). Derive the instance, or key the map by a value that keeps only the fields that matter
  in `Fixtures.Unsupported.localErase`
-/
#guard_msgs in
@[leanto] def localErase (a b : Release) : Nat := (((∅ : Std.HashMap Release Nat).insert a 1).erase b).size

/--
error: `Std.HashMap.insert` with keys of type `Fixtures.Unsupported.Release` is not supported: its `BEq` instance `Fixtures.Unsupported.instBEqRelease` is not equality by value (generated maps and sets compare keys field by field, like `deriving BEq` or `deriving DecidableEq`). Derive the instance, or key the map by a value that keeps only the fields that matter
  in `Fixtures.Unsupported.localFold`
-/
#guard_msgs in
@[leanto] def localFold (xs : List Release) : Nat :=
  (xs.foldl (fun (m : Std.HashMap Release Nat) r => m.insert r r.major) ∅).size

/--
error: `Std.HashMap.insert` with keys of type `Fixtures.Unsupported.Release` is not supported: its `BEq` instance `Fixtures.Unsupported.instBEqRelease` is not equality by value (generated maps and sets compare keys field by field, like `deriving BEq` or `deriving DecidableEq`). Derive the instance, or key the map by a value that keeps only the fields that matter
  in `Fixtures.Unsupported.localLoop`
-/
#guard_msgs in
@[leanto] def localLoop (xs : List Release) : Nat := Id.run do
  let mut m : Std.HashMap Release Nat := {}
  for x in xs do
    m := m.insert x 1
  return m.size

/--
error: `Std.HashSet.insert` with keys of type `Fixtures.Unsupported.Release` is not supported: its `BEq` instance `Fixtures.Unsupported.instBEqRelease` is not equality by value (generated maps and sets compare keys field by field, like `deriving BEq` or `deriving DecidableEq`). Derive the instance, or key the map by a value that keeps only the fields that matter
  in `Fixtures.Unsupported.localSet`
-/
#guard_msgs in
@[leanto] def localSet (a b : Release) : Bool := ((∅ : Std.HashSet Release).insert a).contains b

/--
error: `Std.HashSet.emptyWithCapacity` with keys of type `Fixtures.Unsupported.Release` is not supported: its `BEq` instance `Fixtures.Unsupported.instBEqRelease` is not equality by value (generated maps and sets compare keys field by field, like `deriving BEq` or `deriving DecidableEq`). Derive the instance, or key the map by a value that keeps only the fields that matter
  in `Fixtures.Unsupported.localSetCapacity`
-/
#guard_msgs in
@[leanto] def localSetCapacity (a b : Release) : Nat := (((Std.HashSet.emptyWithCapacity 4 : Std.HashSet Release).insert a).erase b).size

/--
error: `Std.HashSet.emptyWithCapacity` with keys of type `Nat` is not supported: its `BEq` instance (a hand-written `BEq.mk …`) is not equality by value (generated maps and sets compare keys field by field, like `deriving BEq` or `deriving DecidableEq`). Derive the instance, or key the map by a value that keeps only the fields that matter
  in `Fixtures.Unsupported.localInstance`
-/
#guard_msgs in
/-- A hand-written instance in a local `let`, passed explicitly. -/
@[leanto] def localInstance (a b : Nat) : Bool :=
  let parity : BEq Nat := ⟨fun x y => x % 2 == y % 2⟩
  @Std.HashSet.contains Nat parity _ (@Std.HashSet.insert Nat parity _ (@Std.HashSet.emptyWithCapacity Nat parity _ 8) a) b

/-- A derived instance on a structure with a `Release` field: it compares
that field with `Release`'s hand-written `BEq`. -/
structure Tagged where
  r : Release
  n : Nat
  deriving BEq, Hashable

/--
error: `Std.HashSet.insert` with keys of type `Fixtures.Unsupported.Tagged` is not supported: its `BEq` instance `Fixtures.Unsupported.instBEqRelease` is not equality by value (generated maps and sets compare keys field by field, like `deriving BEq` or `deriving DecidableEq`). Derive the instance, or key the map by a value that keeps only the fields that matter
  in `Fixtures.Unsupported.localDerived`
-/
#guard_msgs in
@[leanto] def localDerived (a b : Tagged) : Bool := ((∅ : Std.HashSet Tagged).insert a).contains b

/--
error: `Std.HashSet.toList` is not supported: its result depends on the order of the set's elements, which comes from Lean's hash table layout. Keep a list of the elements alongside the set instead, or only use the list in ways that ignore its order (`HashSet.ofList (s.toList.map f)`, `length`, `any`, `all`, `contains`)
  in `Fixtures.Unsupported.seenAsList`
-/
#guard_msgs in
/-- A set's elements as a list compared with other lists: `==` on lists
depends on their order (only the haystack of `contains`/`elem` may be a list
in host order). -/
@[leanto] def seenAsList (xss : List (List Nat)) (s : Std.HashSet Nat) : Bool := xss.contains s.toList

/--
error: `Std.HashSet.toList` is not supported: its result depends on the order of the set's elements, which comes from Lean's hash table layout. Keep a list of the elements alongside the set instead, or only use the list in ways that ignore its order (`HashSet.ofList (s.toList.map f)`, `length`, `any`, `all`, `contains`)
  in `Fixtures.Unsupported.elemAsList`
-/
#guard_msgs in
@[leanto] def elemAsList (xss : List (List Nat)) (s : Std.HashSet Nat) : Bool := List.elem s.toList xss

def sqImpl (n : Nat) : Nat := n * n + 1

/-- A user `@[implemented_by]` (here deliberately not equal to the
definition) reached from a do-block: Lean's stored code, which leanto
uses for do-blocks, already calls the replacement. -/
@[implemented_by sqImpl] def sq (n : Nat) : Nat := n * n

/--
error: `Fixtures.Unsupported.sq` has `@[implemented_by Fixtures.Unsupported.sqImpl]`, which leanto does not support: Lean runs `Fixtures.Unsupported.sqImpl`, proofs are about `Fixtures.Unsupported.sq`, and nothing checks that the two agree (Lean's stored code may even have `Fixtures.Unsupported.sqImpl` inlined). Remove the attribute, or keep `Fixtures.Unsupported.sq` out of exported code
  in `Fixtures.Unsupported.sumSq`
-/
#guard_msgs in
@[leanto] def sumSq (xs : List Nat) : Nat := Id.run do
  let mut acc := 0
  for x in xs do acc := acc + sq x
  return acc

/- The same declaration called from ordinary code: the `early` LCNF would
translate `sq`'s own definition while Lean runs `sqImpl` (`#eval` and every
vector Lean computes), so it is rejected there too. -/
/--
error: `Fixtures.Unsupported.sq` has `@[implemented_by Fixtures.Unsupported.sqImpl]`, which leanto does not support: Lean runs `Fixtures.Unsupported.sqImpl`, proofs are about `Fixtures.Unsupported.sq`, and nothing checks that the two agree (Lean's stored code may even have `Fixtures.Unsupported.sqImpl` inlined). Remove the attribute, or keep `Fixtures.Unsupported.sq` out of exported code
  in `Fixtures.Unsupported.sqTwice`
-/
#guard_msgs in
@[leanto] def sqTwice (n : Nat) : Nat := sq (sq n)

@[inline] def cubeImpl (n : Nat) : Nat := n * n * n + 1

/-- A replacement Lean inlines: the stored code of a do-block names neither
`cube` nor `cubeImpl`. -/
@[implemented_by cubeImpl] def cube (n : Nat) : Nat := n * n * n

/--
error: `Fixtures.Unsupported.cube` has `@[implemented_by Fixtures.Unsupported.cubeImpl]`, which leanto does not support: Lean runs `Fixtures.Unsupported.cubeImpl`, proofs are about `Fixtures.Unsupported.cube`, and nothing checks that the two agree (Lean's stored code may even have `Fixtures.Unsupported.cubeImpl` inlined). Remove the attribute, or keep `Fixtures.Unsupported.cube` out of exported code
  in `Fixtures.Unsupported.sumCubes`
-/
#guard_msgs in
@[leanto] def sumCubes (xs : List Nat) : Nat := Id.run do
  let mut acc := 0
  for x in xs do acc := acc + cube x
  return acc

/-! Unproved `@[csimp]` lemmas and `sorry` in proofs: the code would not
compute what the definitions say. -/

def inc (n : Nat) : Nat := n + 1
def incBy2 (n : Nat) : Nat := n + 2

/-- warning: declaration uses `sorry` -/
#guard_msgs in
@[csimp] theorem inc_eq : @inc = @incBy2 := sorry

/--
error: `Fixtures.Unsupported.inc` is replaced in compiled code by the `@[csimp]` lemma `Fixtures.Unsupported.inc_eq`, whose proof uses `sorryAx` or a non-standard axiom: the replacement is not known to agree with the definition. Prove the lemma with the standard axioms, or remove `@[csimp]`
  in `Fixtures.Unsupported.useInc`
-/
#guard_msgs in
@[leanto] def useInc (n : Nat) : Nat := inc n

/- A proof by `sorry` of a false bound: the value is outside `Nat53`. -/
/--
error: `Fixtures.Unsupported.overMax` depends on `sorryAx`: a `sorry`, even in a proof, is not supported in exported code and its dependencies (the generated code would compute values that the types rule out). Prove it, or keep it out of exported code
  in `Fixtures.Unsupported.overMax`
---
warning: declaration uses `sorry`
-/
#guard_msgs in
@[leanto] def overMax : Leanto.Nat53 := Leanto.Nat53.mk (Leanto.max53 + 1) (by sorry)

/-- `sorry` in a proof passed to a helper. -/
def half (n : Nat) (_h : n % 2 = 0) : Nat := n / 2

/--
error: `Fixtures.Unsupported.halfOf3` depends on `sorryAx`: a `sorry`, even in a proof, is not supported in exported code and its dependencies (the generated code would compute values that the types rule out). Prove it, or keep it out of exported code
  in `Fixtures.Unsupported.halfOf3`
---
warning: declaration uses `sorry`
-/
#guard_msgs in
@[leanto] def halfOf3 : Nat := half 3 (by sorry)

/-! String positions (`Fixtures.StrPos` has what works). -/

/--
error: Lean's iterators (`Std.Iter`: `s.split p` in a `for` loop or a fold, `(s.split p).map f`, `s.positions`, `s.chars`, …) are not supported, except the pieces of a split as a list: take `(s.split p).toList` (or `toArray`) and loop over that, or `s.toList` for the characters
  in `Fixtures.Unsupported.splitLoop`
-/
#guard_msgs in
/-- A `for` loop over the pieces of a split: Lean inlines the iterator's
internals. -/
@[leanto] def splitLoop (s : String) : Nat := Id.run do
  let mut n := 0
  for part in s.split ',' do
    n := n + part.utf8ByteSize
  return n

/--
error: Lean's iterators (`Std.Iter`: `s.split p` in a `for` loop or a fold, `(s.split p).map f`, `s.positions`, `s.chars`, …) are not supported, except the pieces of a split as a list: take `(s.split p).toList` (or `toArray`) and loop over that, or `s.toList` for the characters
  in `Fixtures.Unsupported.splitMap`
-/
#guard_msgs in
@[leanto] def splitMap (s : String) : List String := ((s.split ',').map (·.copy)).toList

/--
error: Lean's iterators (`Std.Iter`: `s.split p` in a `for` loop or a fold, `(s.split p).map f`, `s.positions`, `s.chars`, …) are not supported, except the pieces of a split as a list: take `(s.split p).toList` (or `toArray`) and loop over that, or `s.toList` for the characters
  in `Fixtures.Unsupported.positionsList`
-/
#guard_msgs in
@[leanto] def positionsList (s : String) : List Nat := s.positions.toList.map (·.val.offset.byteIdx)

/--
error: a `String.Slice`'s underlying string and its bounds in that string (`str`, `startInclusive`, `endExclusive`, `Slice.Pos.str`) are not supported: leanto represents a slice by its contents. Positions within the slice (`startPos`, `endPos`, `find?`, `Pos.get`, …) work, and `copy` gives the contents
  in `Fixtures.Unsupported.sliceStr`
-/
#guard_msgs in
/-- A slice passed in: its string and bounds are not known. -/
@[leanto] def sliceStr (sl : String.Slice) : String := sl.str

/--
error: a `String.Slice`'s underlying string and its bounds in that string (`str`, `startInclusive`, `endExclusive`, `Slice.Pos.str`) are not supported: leanto represents a slice by its contents. Positions within the slice (`startPos`, `endPos`, `find?`, `Pos.get`, …) work, and `copy` gives the contents
  in `String.Slice.Pos.str`, needed by `Fixtures.Unsupported.slicePosStr`
-/
#guard_msgs in
/-- A slice's position as a position in its string. -/
@[leanto] def slicePosStr (s : String) : Nat :=
  let sl := s.toSlice.drop 1
  sl.startPos.str.offset.byteIdx

/-! Java: two modules differing only in case would be one file
(`fixtures/cases/Util.java`); `leanto gen --to java` stops with this error
instead of letting one overwrite the other. (Modules differing only in case
cannot be checked in here: they would be one file on case-insensitive
checkouts, so the check runs on the IR.) -/
#guard Leanto.Backend.Java.pathClash?
    #[{ name := `Fixtures.Cases.Util, types := [], fns := [] },
      { name := `Fixtures.Cases.util, types := [], fns := [] }] ==
  some "modules `Fixtures.Cases.Util` and `Fixtures.Cases.util` would both be written to \
    `fixtures/cases/Util.java` (Java packages are lowercase, classes capitalised); rename one of them"
#guard Leanto.Backend.Java.pathClash?
    #[{ name := `Fixtures.Util.Helpers, types := [], fns := [] },
      { name := `Fixtures.util.Helpers, types := [], fns := [] }] ==
  some "modules `Fixtures.Util.Helpers` and `Fixtures.util.Helpers` would both be written to \
    `fixtures/util/Helpers.java` (Java packages are lowercase, classes capitalised); rename one of them"
#guard Leanto.Backend.Java.pathClash?
    #[{ name := `Fixtures.Cases.Util, types := [], fns := [] },
      { name := `Fixtures.Cases.Utils, types := [], fns := [] }] == none

-- `partial` is reported while Lean elaborates the file, as the rest is
-- (it used to reach only `leanto gen`), with the rewrites Lean accepts
/--
error: `partial` (and `opaque`) definitions are not supported: Lean proves nothing about them, so no spec can hold of them. Recurse on a smaller argument (`xs` of `x :: xs`, `n` of `n + 1`: structural recursion); or keep the recursion and say what decreases, `termination_by <measure>` after the body (and `decreasing_by omega` or `decreasing_by simp_wf; omega` if Lean cannot see it decrease); or add a fuel parameter (`fuel : Nat`, one less on each call, a default result at `0`) and pass a bound from the caller
  in `Fixtures.Unsupported.doubleUntil`
-/
#guard_msgs in
@[leanto] partial def doubleUntil (n : Nat) : Nat := if n > 100 then n else doubleUntil (n * 2 + 1)

/-- The same loop with a measure: supported. -/
@[leanto] def doubleUntil' (n : Nat) : Nat := if n > 100 then n else doubleUntil' (n * 2 + 1)
termination_by 101 - n
decreasing_by omega

/--
error: `Array.filterMap` is not supported yet: Lean's library writes it over a monad (`Id`), which leanto does not translate. Use the `List` version, which costs nothing (a `List` and an `Array` are the same value in generated code): `xs.toList.filterMap …` (and `.toArray` on an array result), or write it with `foldl`, `any`/`all`, `findIdx?`, `find?` or a `for` loop (docs/limitations.md)
  in `Array.filterMap`, needed by `Fixtures.Unsupported.bigOnes`
-/
#guard_msgs in
@[leanto] def bigOnes (xs : Array Nat) : Array Nat := xs.filterMap fun x => if x > 2 then some x else none

/-- The `List` version: supported. -/
@[leanto] def bigOnes' (xs : Array Nat) : Array Nat := (xs.toList.filterMap fun x => if x > 2 then some x else none).toArray

-- `HashMap.alter` in a `for` loop: now supported by the Meta/Expr frontend
@[leanto] def alterLoop (xs : List Nat) : Std.HashMap Nat Nat := Id.run do
  let mut m : Std.HashMap Nat Nat := {}
  for x in xs do
    m := m.alter x fun | none => some 1 | some n => some (n + 1)
  return m

-- The signed fixed-width conversions (`Float.toInt8`..`toInt64`) are
-- rejected with a located error: their results have no Core IR type (this
-- Lean's `Int8`.. are structures over `UInt8`..), so lowering one would
-- emit a foreign struct (docs/limitations.md, "located error, never
-- translated approximately"). The same holds for the `Int8`..`Int64` types
-- themselves.
/--
error: `Float.toInt16` is not supported: leanto has no signed fixed-width integer type (`Int8`..`Int64` are structures over `UIntN` in the toolchain), so the result could not be represented faithfully. `Float.toUInt8`..`toUInt64` (the same truncation, unsigned) and `Float.ofInt`/`Nat.toFloat` (the other direction) are supported
  in `Fixtures.Unsupported.to16`
-/
#guard_msgs in
@[leanto] def to16 (x : Float) : UInt16 := (x.toInt16).toUInt16

end Fixtures.Unsupported
