import Leanto
/-! A user type named like an item of the generated `lean` module (Lean's
`Ordering`), in a module that also uses Lean's `Ordering`. -/
namespace Probe.Clash

@[leanto] inductive Ordering where
  | before | after
  deriving BEq

@[leanto] def order (a b : Nat) : Ordering :=
  if a < b then .before else .after

/-- Lean's own `Ordering`, as a value. -/
@[leanto] def leanCmp (a b : Nat) : _root_.Ordering := compare a b

@[leanto] def report : List String :=
  [toString (order 1 2 == .before), toString (leanCmp 3 2 == .gt)]

end Probe.Clash
