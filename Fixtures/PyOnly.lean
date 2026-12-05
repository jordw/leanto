import Leanto
import Std.Data.HashMap
import Fixtures.PyOnly.Pkg.Child
/-! Shapes only the Python backend is tested on so far (audit/py, 2026-12-05):
other backends print type parameters the same way (`α` → `A`) and would need
the same fixes before these can move into the `Fixtures` root. bin/test
generates this module on its own into tests/py/pyonly (a snapshot) and
tests/py/pyonly_test.py replays the `#guard`s. -/

namespace Fixtures.PyOnly

/-- A class named like a type parameter (`α` prints as `A`): the parameter
must be renamed, or `A(x=n)` calls the `TypeVar` (audit/py F4). -/
@[leanto] structure A where
  x : Nat
  deriving BEq

@[leanto] def pairWithA {α : Type} (y : α) (n : Nat) : α × A := (y, ⟨n⟩)

#guard (pairWithA "s" 3).1 = "s" && (pairWithA "s" 3).2 == ⟨3⟩

/-- A generic structure whose parameter would print as `A` too. -/
@[leanto] structure Box (α : Type) where
  item : α
  tag : A

@[leanto] def boxA {α : Type} (v : α) : Box α := ⟨v, ⟨7⟩⟩

@[leanto] def boxTag (b : Box String) : Nat := b.tag.x + b.item.length

#guard boxTag (boxA "abc") = 10

/-- A structure holding a map host code passes: Python copies a host `dict`
once (`rt.map_in`, `__post_init__`), so changing the dict later cannot change
the value (audit/py F8). -/
@[leanto] structure Reg where
  m : Std.HashMap String Nat
  owner : String

@[leanto] def mkReg (m : Std.HashMap String Nat) (owner : String) : Reg := ⟨m, owner⟩

@[leanto] def regGet (r : Reg) (k : String) : Nat := r.m.getD k 0

#guard regGet (mkReg (Std.HashMap.ofList [("a", 1)]) "me") "a" = 1

/-- Enum constants in a list literal: `rt.list_cons("none", …)` widened them
to `str`, which pyright --strict rejected as a `Kw` (audit/py F9); a tuple
literal keeps their literal types. -/
@[leanto] inductive Kw where
  | none | true | «class» | «import»
  deriving BEq, Repr

@[leanto] def kwCode : Kw → Nat
  | .none => 0 | .true => 1 | .class => 2 | .import => 3

@[leanto] def kwCodes : List Nat := [Kw.none, .true, .class, .import].map kwCode

#guard kwCodes = [0, 1, 2, 3]

end Fixtures.PyOnly
