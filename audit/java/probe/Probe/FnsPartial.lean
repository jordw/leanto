import Leanto
/-! A function-value parameter applied to fewer arguments than it takes. -/
namespace Probe.FnsPartial
@[leanto] def curried (f : Nat → Nat → Nat) (xs : List Nat) : List Nat := xs.map (f 3)
#eval curried (· * 10 + ·) [1, 2]
end Probe.FnsPartial
