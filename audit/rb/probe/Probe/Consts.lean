import Leanto
namespace Probe.Consts

-- types named like Ruby core / runtime constants
@[leanto] structure Leanto where
  n : Nat
@[leanto] structure Some where
  v : Nat
@[leanto] structure Ok where
  v : Nat
@[leanto] structure Comparable where
  v : Nat
@[leanto] structure Struct where
  v : Nat
@[leanto] structure Set where
  v : Nat
@[leanto] structure Data where
  v : Nat

@[leanto] def useAll (a : Leanto) (b : Some) (c : Ok) (d : Comparable) (e : Struct) (f : Set) (g : Data) : Nat :=
  a.n - b.v + c.v + d.v + e.v + f.v + g.v

@[leanto] def strBuild (n : Nat) : String := Id.run do
  let mut s := ""
  for i in [0:n] do s := s ++ toString i
  return s
@[leanto] def maybe (n : Nat) : Except String (Option (Option Nat)) := if n == 0 then .error "z" else .ok (some none)

end Probe.Consts
