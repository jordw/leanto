import tests.fixtures.machine.MachineStrong

/-! The liveness certificates of `tests.fixtures.machine.MachineStrong`, discharged as
theorems (Leanto/Machine.lean). `native_decide` runs the compiled search
and checker and trusts the Lean compiler, unlike leanto's kernel-checked
proofs. -/

namespace Fixtures.MachineStrong

open Leanto

/-- Strong fairness of both families: the certificate, with its nested cuts,
passes the check. -/
theorem lockStrong_liveCertified : lockStrong.liveCertified = true := by native_decide

/-- Every strongly fair run of the bounded `lockStrong` reaches `done`. -/
theorem lockStrong_live :
    ∀ l ∈ lockStrong.live, ∀ ρ : Machine.Run St In,
      lockStrong.IsRun ρ → lockStrong.Fair ρ → Machine.Holds l ρ :=
  lockStrong.live_of_certified lockStrong_liveCertified

/-- Weak fairness of `ta` with strong fairness of `f1`. -/
theorem lockMixed_liveCertified : lockMixed.liveCertified = true := by native_decide

theorem lockMixed_live :
    ∀ l ∈ lockMixed.live, ∀ ρ : Machine.Run St In,
      lockMixed.IsRun ρ → lockMixed.Fair ρ → Machine.Holds l ρ :=
  lockMixed.live_of_certified lockMixed_liveCertified

/-- The check is not vacuous: the passing certificate without its node
kinds is rejected. -/
theorem lockStrong_cert_without_kinds_rejected :
    (lockStrong.live.all fun l => lockStrong.checkLiveCert lockStrong.bfs.visitedList l
      { lockStrong.liveCert lockStrong.bfs l with kinds := [] }) = false := by native_decide

/-- Where the property fails under the fairness, no certificate is accepted. -/
theorem lockWeak_not_certified : lockWeak.liveCertified = false := by native_decide

theorem lockStrongF1_not_certified : lockStrongF1.liveCertified = false := by native_decide

theorem lockStrongF2_not_certified : lockStrongF2.liveCertified = false := by native_decide

end Fixtures.MachineStrong
