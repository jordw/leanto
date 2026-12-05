import Leanto
namespace Probe.Clash

-- names that collide after snake_case / capitalisation
@[leanto] inductive Key | a | A | fooBar | foo_bar
  deriving BEq, Repr
@[leanto] def keyIdx : Key → Nat | .a => 0 | .A => 1 | .fooBar => 2 | .foo_bar => 3

@[leanto] inductive Node | leaf | Leaf (n : Nat)
@[leanto] def nodeIdx : Node → Nat | .leaf => 0 | .Leaf n => n + 1

@[leanto] structure Twin where
  fooBar : Nat
  foo_bar : Nat
@[leanto] def twinDiff (t : Twin) : Int := (t.fooBar : Int) - t.foo_bar

end Probe.Clash
