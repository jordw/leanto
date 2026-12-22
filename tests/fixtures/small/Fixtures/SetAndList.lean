import Leanto
/-! A `Leanto.Set` or a `Leanto.Map` beside a list in one signature: the type of the host's twin names the instance
that such a type is over (Leanto/Frontend/HostTwin.lean). -/
namespace Small.Fixtures.SetAndList

/-- The elements, in order. -/
@[leanto] def elements (s : Leanto.Set String) : List String := s.toList

/-- Those of `xs` that `s` has. -/
@[leanto] def known (s : Leanto.Set Nat) (xs : List Nat) : List Nat := xs.filter s.contains

/-- What `m` has for each of `ks`, or 0. -/
@[leanto] def prices (m : Leanto.Map String Nat) (ks : List String) : List Nat := ks.map fun k => (m.get? k).getD 0

end Small.Fixtures.SetAndList
