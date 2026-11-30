import Leanto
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

/-- Generic code: `some x` with `x : α` is not boxed, whatever `α` is. -/
def lastOf : List α → Option α
  | [] => none
  | [x] => some x
  | _ :: xs => lastOf xs

/--
error: calling `Fixtures.Unsupported.lastOf` with type argument `Option Nat` is not supported yet: generic code does not box an `Option` of its type parameter, so `some none` and `none` would be the same value
  in `Fixtures.Unsupported.nested`
-/
#guard_msgs in
/-- Generic code instantiated with an `Option` would collapse `some none`
to `none` in TypeScript, Ruby and Python. -/
@[leanto] def nested (xs : List (Option Nat)) : Nat :=
  match lastOf xs with
  | some (some n) => n
  | _ => 0

/-- A field `Option α`, in generic code over `Holder`. -/
structure Holder (α : Type) where
  v : Option α

/--
error: `Fixtures.Unsupported.Holder` with type argument `Option Nat` is not supported yet: a field of `Fixtures.Unsupported.Holder` wraps that type parameter in `Option`, which generic code does not box, so `some none` and `none` would be the same value
  in `Fixtures.Unsupported.holder`
-/
#guard_msgs in
/-- `Holder (Option Nat)` would nest the field's `Option`. -/
@[leanto] def holder (h : Holder (Option Nat)) : Nat :=
  match h.v with
  | some (some n) => n
  | _ => 0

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
warning: calling `Fixtures.Unsupported.lastOf` with type argument `Option String` is not supported yet: generic code does not box an `Option` of its type parameter, so `some none` and `none` would be the same value
  in `Fixtures.Unsupported.nestedWarn`
-/
#guard_msgs in
set_option leanto.check.warn true in
/-- `leanto.check.warn`: report warnings instead of errors. -/
@[leanto] def nestedWarn (xs : List (Option String)) : Nat :=
  match lastOf xs with
  | some (some s) => s.length
  | _ => 0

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

end Fixtures.Unsupported
