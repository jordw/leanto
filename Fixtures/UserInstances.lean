import Leanto

/-!
# Hand-written `BEq`, `Ord`, `Hashable` and `Inhabited` instances

The generated functions use these instances as Lean does. In Rust, host code
also compares, orders and hashes the generated types with `==`, `<`, `sort`,
`HashSet` and `BTreeMap`: the types implement `PartialEq`, `Hash` and
`Default` by calling the instances below, not field by field, and have
`lean_compare` for Lean's `compare` (`Ord` only where Lean proves it agrees
with `==`: Fixtures/LeanCompare.lean) (audit/rs R8;
tests/rs/tests/user_instances.rs replays tests/vectors/userinstances.json,
Lean's own results on `keys`, `revs`, `tasks`, `shapes`, and the colors
`[red, crimson, blue, red]`).
-/

namespace Fixtures.UserInstances

def lower (s : String) : String := String.ofList (s.toList.map Char.toLower)

/-- Case-insensitive (ASCII) equality, with a hash that agrees with it. No
`Ord`: Rust gets none (a field-by-field one would disagree with `==`). -/
@[leanto] structure Key where
  name : String

instance : BEq Key := ⟨fun a b => lower a.name == lower b.name⟩
instance : Hashable Key := ⟨fun k => (lower k.name).length.toUInt64⟩

@[leanto] def keys : List Key := [⟨"Ab"⟩, ⟨"aB"⟩, ⟨"ab"⟩, ⟨"x"⟩, ⟨"X"⟩, ⟨"abc"⟩, ⟨""⟩]

@[leanto] def keyEq (a b : Key) : Bool := a == b

/-- Derived `BEq`, reversed order (no `LawfulBEqOrd`: Rust has no `Ord`). -/
@[leanto] structure Rev where
  v : Nat
  deriving BEq, Hashable

instance : Ord Rev := ⟨fun a b => compare b.v a.v⟩

@[leanto] def revs : List Rev := [⟨3⟩, ⟨1⟩, ⟨2⟩, ⟨10⟩, ⟨1⟩, ⟨0⟩]

@[leanto] def revCompare (a b : Rev) : Ordering := compare a b

/-- An order by priority alone, coarser than the derived `==`: Rust has no
`Ord` (it would disagree with `==`), only `lean_compare`. -/
@[leanto] structure Task where
  pri : Nat
  name : String
  deriving BEq, Hashable

instance : Ord Task := ⟨fun a b => compare a.pri b.pri⟩

@[leanto] def tasks : List Task := [⟨2, "b"⟩, ⟨1, "z"⟩, ⟨2, "a"⟩, ⟨1, "z"⟩, ⟨0, "q"⟩]

@[leanto] def taskCompare (a b : Task) : Ordering := compare a b

/-- A union ordered by area, constructors with and without fields. -/
@[leanto] inductive Shape where
  | dot
  | square (side : Nat)
  | rect (w h : Nat)
  deriving BEq, Hashable

def Shape.area : Shape → Nat
  | .dot => 0
  | .square s => s * s
  | .rect w h => w * h

instance : Ord Shape := ⟨fun a b => compare a.area b.area⟩

@[leanto] def shapes : List Shape := [.rect 2 3, .dot, .square 2, .rect 1 4, .square 3, .dot, .rect 3 3]

@[leanto] def shapeCompare (a b : Shape) : Ordering := compare a b

/-- An enum where two constructors are equal. -/
@[leanto] inductive Color where
  | red | crimson | blue

instance : BEq Color := ⟨fun a b => match a, b with
  | .blue, .blue => true
  | .blue, _ | _, .blue => false
  | _, _ => true⟩

instance : Hashable Color := ⟨fun | .blue => 1 | _ => 0⟩

@[leanto] def colorEq (a b : Color) : Bool := a == b

/-- A derived `BEq` over a field with a hand-written one: Rust's derived
`PartialEq` uses `Key`'s. -/
@[leanto] structure Tagged where
  key : Key
  n : Nat
  deriving BEq

@[leanto] def taggedEq (a b : Tagged) : Bool := a == b

/-- `default` is not the derived one. -/
@[leanto] structure Cfg where
  retries : Nat
  name : String

instance : Inhabited Cfg := ⟨{ retries := 3, name := "dflt" }⟩

@[leanto] def cfgAt (cs : Array Cfg) (i : Nat) : Cfg := cs[i]!

/-- A generic type with a hand-written `BEq`: Rust leaves `PartialEq`,
`Ord` and `Hash` out. -/
@[leanto] structure Wrap (α : Type) where
  val : α

instance [BEq α] : BEq (Wrap α) := ⟨fun _ _ => true⟩

@[leanto] def wrapEq (a b : Wrap Nat) : Bool := a == b

end Fixtures.UserInstances
