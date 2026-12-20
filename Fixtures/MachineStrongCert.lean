import Fixtures.MachineStrong

/-! The liveness certificates of `Fixtures.MachineStrong`, discharged as
theorems (Leanto/Machine.lean). `native_decide` runs the compiled search
and checker and trusts the Lean compiler, unlike leanto's kernel-checked
proofs. -/

namespace Fixtures.MachineStrong

open Leanto

instance : LawfulBEq St where
  eq_of_beq {a b} h := by
    obtain ⟨a0, b0, d0⟩ := a
    obtain ⟨a1, b1, d1⟩ := b
    have h' : (a0 == a1 && (b0 == b1 && d0 == d1)) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    subst h1 h2 h3
    rfl
  rfl {a} := by
    obtain ⟨a0, b0, d0⟩ := a
    show (a0 == a0 && (b0 == b0 && d0 == d0)) = true
    simp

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
