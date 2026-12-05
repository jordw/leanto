import Leanto

/-! Fields and constructors whose Lean names are not identifiers of every
language (TypeScript audit #2). Generated code names them `d`, `x_`,
`hidden`, `proto__`, `get_`, but their JSON keys and tags stay Lean's own (the ones
`deriving Leanto.EncodeJson` writes): tests/vectors/Codecs.lean checks every
language's codec against Lean's JSON (`names.*`). -/

namespace Fixtures.JsonNames

structure Rate where
  δ : Nat
  x' : Nat
  _hidden : Nat
  __proto__ : String
  get? : Option Nat
  deriving Repr

inductive Shape where
  | «circle'» (r : Nat)
  | _square (side : Nat)
  | γ (δ : Nat) (x' : String)
  deriving Repr

inductive Dir where
  | «north'» | _south | η
  deriving Repr

@[leanto] def mkRate (n : Nat) : Rate :=
  { δ := n, x' := n + 1, _hidden := n + 2, __proto__ := s!"p{n}", get? := some n }

@[leanto] def mkShapes (n : Nat) : List Shape :=
  [.«circle'» n, ._square (n + 1), .γ (n + 2) "x"]

@[leanto] def mkDir (n : Nat) : Dir :=
  match n % 3 with
  | 0 => .«north'»
  | 1 => ._south
  | _ => .η

/-- Lean reads the renamed fields as any other. -/
@[leanto] def rateSum (r : Rate) : Nat := r.δ + r.x' + r._hidden + r.__proto__.length

end Fixtures.JsonNames
