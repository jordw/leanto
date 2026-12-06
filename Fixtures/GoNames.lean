import Leanto

/-! Declarations whose Go names collide (audit/go G19): `leanto gen --to go`
names them deterministically, whatever their order, and warns naming the
Lean declarations (bin/test, expected output in tests/errors/GoNames.txt):
`foo_bar` and `fooBar` are `FooBar` and `FooBar2` in the order of their Lean
names, the function `stats` next to the type `Stats` is `StatsFn`, the
constructor `Shape.circle` next to the type `ShapeCircle` is
`Shape_Circle`. A structure with a field `marshalJSON` gets no
`MarshalJSON`/`UnmarshalJSON` methods (Go rejects a field and a method of
one name), with a warning. Not imported by `Fixtures`. -/

namespace Fixtures.GoNames

@[leanto] def foo_bar (n : Nat) : Nat := n + 2

@[leanto] def fooBar (n : Nat) : Nat := n + 1

@[leanto] structure Stats where
  count : Nat

@[leanto] def stats (n : Nat) : Stats := { count := n }

@[leanto] inductive Shape where
  | circle (r : Nat)
  | dot

@[leanto] structure ShapeCircle where
  radius : Nat

@[leanto] structure Wire where
  marshalJSON : String
  n : Nat

@[leanto] def mkWire (n : Nat) : Wire := { marshalJSON := "x", n }

end Fixtures.GoNames
