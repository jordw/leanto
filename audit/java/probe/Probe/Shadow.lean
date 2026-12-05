import Leanto

/-! The known case (docs/findings.md, 2026-12-04): a constructor named like
another type of the module. -/
namespace Probe.Shadow

@[leanto] structure Payment where
  cents : Nat

@[leanto] inductive Response where
  | payment (p : Payment)
  | refused (reason : String)

@[leanto] def describe : Response → String
  | .payment p => toString p.cents
  | .refused r => r

end Probe.Shadow
