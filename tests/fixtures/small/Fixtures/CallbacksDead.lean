import Leanto
/-! Call-only host callbacks whose result Lean never uses, or uses on one path only: Lean's compiler drops or
moves such a call, so the host is called as Lean calls it (CallbacksDeadCheck). -/
namespace Small.Fixtures.CallbacksDead

@[leanto] def unusedLet (f : Nat → Nat) (a : Nat) : Nat :=
  let _x := f a
  if a > 5 then f (a + 1) else a

@[leanto] def oneBranch (p : Nat → Bool) (f : Nat → Nat) (a : Nat) : Nat :=
  let x := f a
  if p a then x else 0

end Small.Fixtures.CallbacksDead
