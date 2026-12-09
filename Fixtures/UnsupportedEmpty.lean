import Leanto

/-! Types with no constructors: no value of them exists, and leanto cannot
generate code for them (TypeScript, Python, Java, Go, Rust and the Ruby RBS
all print an empty union or enum). `tests/errors/UnsupportedEmpty.txt` and
`#guard_msgs` check the located errors. A declared empty type that no exported
function reaches (`Unused`) is not an error: it never reaches leanto. -/

namespace Fixtures.UnsupportedEmpty

/-- No constructors. -/
inductive Never : Type where

/-- No constructors, with a type parameter. -/
inductive NeverP (α : Type) : Type where

/-- Declared, and used by no exported function. -/
inductive Unused : Type where

/-- A structure with an empty type inside `Option`. -/
structure Holder where
  x : Option Never

-- A parameter of a user empty type.
/--
error: `Fixtures.UnsupportedEmpty.Never` has no constructors; no value of it exists, and leanto cannot generate code for an empty type (use `Unit`, or an inductive with a constructor)
  in `Fixtures.UnsupportedEmpty.fromNever`
-/
#guard_msgs in
@[leanto] def fromNever (n : Never) : Nat := nomatch n

-- A result of `Option` of a user empty type.
/--
error: `Fixtures.UnsupportedEmpty.Never` has no constructors; no value of it exists, and leanto cannot generate code for an empty type (use `Unit`, or an inductive with a constructor)
  in `Fixtures.UnsupportedEmpty.noNever`
-/
#guard_msgs in
@[leanto] def noNever (x : Nat) : Option Never := none

-- A `List` of a user empty type.
/--
error: `Fixtures.UnsupportedEmpty.Never` has no constructors; no value of it exists, and leanto cannot generate code for an empty type (use `Unit`, or an inductive with a constructor)
  in `Fixtures.UnsupportedEmpty.lengthNever`
-/
#guard_msgs in
@[leanto] def lengthNever (xs : List Never) : Nat := xs.length

-- `Except` with a user empty type as its error.
/--
error: `Fixtures.UnsupportedEmpty.Never` has no constructors; no value of it exists, and leanto cannot generate code for an empty type (use `Unit`, or an inductive with a constructor)
  in `Fixtures.UnsupportedEmpty.exceptNever`
-/
#guard_msgs in
@[leanto] def exceptNever (e : Except Never Nat) : Nat :=
  match e with
  | .ok n => n
  | .error _ => 0

-- A structure field of `Option` of a user empty type.
/--
error: `Fixtures.UnsupportedEmpty.Never` has no constructors; no value of it exists, and leanto cannot generate code for an empty type (use `Unit`, or an inductive with a constructor)
  in `Fixtures.UnsupportedEmpty.holderSome`
-/
#guard_msgs in
@[leanto] def holderSome (h : Holder) : Nat :=
  match h.x with
  | some _ => 1
  | none => 0

-- A parameterized user empty type.
/--
error: `Fixtures.UnsupportedEmpty.NeverP` has no constructors; no value of it exists, and leanto cannot generate code for an empty type (use `Unit`, or an inductive with a constructor)
  in `Fixtures.UnsupportedEmpty.fromNeverP`
-/
#guard_msgs in
@[leanto] def fromNeverP (n : NeverP Nat) : Nat := nomatch n

-- The core library's `Empty`.
/--
error: `Empty` has no constructors; no value of it exists, and leanto cannot generate code for an empty type (use `Unit`, or an inductive with a constructor)
  in `Fixtures.UnsupportedEmpty.fromEmpty`
-/
#guard_msgs in
@[leanto] def fromEmpty (e : Empty) : Nat := nomatch e

-- `List Empty`.
/--
error: `Empty` has no constructors; no value of it exists, and leanto cannot generate code for an empty type (use `Unit`, or an inductive with a constructor)
  in `Fixtures.UnsupportedEmpty.lengthEmpty`
-/
#guard_msgs in
@[leanto] def lengthEmpty (xs : List Empty) : Nat := xs.length

-- `Except Empty Nat`.
/--
error: `Empty` has no constructors; no value of it exists, and leanto cannot generate code for an empty type (use `Unit`, or an inductive with a constructor)
  in `Fixtures.UnsupportedEmpty.exceptEmpty`
-/
#guard_msgs in
@[leanto] def exceptEmpty (e : Except Empty Nat) : Nat :=
  match e with
  | .ok n => n
  | .error _ => 0

-- The core library's `PEmpty`.
/--
error: `PEmpty` has no constructors; no value of it exists, and leanto cannot generate code for an empty type (use `Unit`, or an inductive with a constructor)
  in `Fixtures.UnsupportedEmpty.fromPEmpty`
-/
#guard_msgs in
@[leanto] def fromPEmpty (e : PEmpty) : Nat := nomatch e

end Fixtures.UnsupportedEmpty
