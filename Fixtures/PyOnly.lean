import Leanto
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

end Fixtures.PyOnly
