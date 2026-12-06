import Leanto
import Fixtures.Trees

/-! What a Go host passes in (audit/go G10, G11, G14, G18, G19): strings,
runes and unions inside structures and lists, slices a result keeps,
enums, a constructor whose Go name a type already has, and recursion
through a lambda run deeper than one goroutine's stack chunk. The Go tests
(tests/go/gohost_test.go) replay Lean's results from
tests/vectors/GoHost.lean. -/

namespace Fixtures.GoHost

@[leanto] inductive Color where
  | red | green | blue
  deriving BEq, Repr

@[leanto] inductive Shape where
  | circle (label : String) (r : Nat)
  | dot

/-- A type named like `Shape.circle`'s Go struct (`ShapeCircle`): the
constructor is `Shape_Circle` (and leanto warns). -/
@[leanto] structure ShapeCircle where
  radius : Nat

@[leanto] structure Order where
  name : String
  tags : List String
  color : Color
  shape : Shape
  note : Option String
  initial : Char

/-- A log holding the list it is given. -/
@[leanto] structure Log where
  entries : List Nat
  n : Nat

@[leanto] def wrap (xs : List Nat) : Log := { entries := xs, n := xs.length }

@[leanto] def total (l : Log) : Nat := l.entries.foldl (· + ·) 0

@[leanto] def colorName : Color → String
  | .red => "red"
  | .green => "green"
  | .blue => "blue"

@[leanto] def shapeInfo : Shape → String
  | .circle l r => s!"{l}:{r}"
  | .dot => "dot"

@[leanto] def describe (o : Order) : String :=
  s!"{o.name} {o.tags.length} {colorName o.color} {shapeInfo o.shape} {o.note.getD "-"} {o.initial.toNat}"

@[leanto] def utf8Info (s : String) : String :=
  s!"{s.utf8ByteSize} {(s.toList.map Char.utf8Size).foldl (· + ·) 0} {s.length}"

@[leanto] def charNat (c : Char) : Nat := c.toNat

@[leanto] def firstTag (o : Order) : String := o.tags.headD ""

@[leanto] def circleArea (c : ShapeCircle) : Nat := 3 * c.radius * c.radius

/-- Applies a host function to every element (its results are checked). -/
@[leanto] def mapNames (f : Nat → String) (xs : List Nat) : List String := xs.map f

/-- Recursion through a lambda (`attach.map`): `Tree.depth` of a path of
`n` nodes, `n + 1`. -/
@[leanto] def pathDepth (n : Nat) : Nat := (Fixtures.Trees.Tree.path n).depth

end Fixtures.GoHost
