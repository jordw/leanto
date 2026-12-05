import Leanto

/-! Identifiers that collide once printed (TypeScript audit #11): `P₁` and
`P₂` are both `P_`, a type parameter `t` prints as `T` next to a structure
`T`, and `{a A}` are both `A`. TypeScript numbers the types (`P_`, `P_2`)
and renames the type parameters (`T2`). Replayed as `collide.*` by
`Fixtures.Cases.run`. -/

namespace Fixtures.Collide

structure P₁ where
  a : Nat
  deriving BEq

structure P₂ where
  b : String
  deriving BEq

structure T where
  n : Nat

structure Box (t : Type) where
  item : t
  other : T

@[leanto] def mkBox {t : Type} (x : t) (n : Nat) : Box t := { item := x, other := { n } }

@[leanto] def twoParams {a A : Type} (x : a) (_y : A) : a := x

@[leanto] def both (n : Nat) (s : String) : P₁ × P₂ := ({ a := n }, { b := s })

@[leanto] def runCollide (w arg : String) : String :=
  let n := arg.length
  if w == "both" then
    let (p, q) := both n arg
    s!"{p.a} {q.b}"
  else if w == "box" then
    let b := mkBox arg n
    s!"{b.item} {b.other.n}"
  else if w == "two" then twoParams arg n
  else "unknown"

end Fixtures.Collide
