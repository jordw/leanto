import Fixtures.MachineMutex

/-! The liveness certificates of `Fixtures.MachineMutex`, discharged as
theorems (Leanto/Machine.lean, "Fair runs, and a certificate for a
liveness pass"). `native_decide` runs the compiled search and checker and
trusts the Lean compiler (a generated `…._native.native_decide.ax_…`
axiom), unlike leanto's kernel-checked proofs. -/

namespace Fixtures.MachineMutex

open Leanto

instance : LawfulBEq Pc where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)
  rfl {a} := by cases a <;> decide

instance : LawfulBEq St where
  eq_of_beq {a b} h := by
    obtain ⟨p0, p1, t⟩ := a
    obtain ⟨p0', p1', t'⟩ := b
    have h' : (p0 == p0' && (p1 == p1' && t == t')) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    subst h1 h2 h3
    rfl
  rfl {a} := by
    obtain ⟨p0, p1, t⟩ := a
    show (p0 == p0 && (p1 == p1 && t == t)) = true
    simp

/-- With weak fairness of each `go`, the safety and the liveness
certificates of `mutexFair` pass. -/
theorem mutexFair_liveCertified : mutexFair.liveCertified = true := by native_decide

/-- Every weakly fair run of the bounded `mutexFair` (inputs `go0`, `go1`,
`nap1` only; finite runs stutter at a stop) reaches the critical section of
process 0, and process 0 gets it once trying: `enters0` and `noStarvation0`. -/
theorem mutexFair_live :
    ∀ l ∈ mutexFair.live, ∀ ρ : Machine.Run St In,
      mutexFair.IsRun ρ → mutexFair.Fair ρ → Machine.Holds l ρ :=
  mutexFair.live_of_certified mutexFair_liveCertified

/-- The check does not accept a certificate where the property fails: no
fairness (`mutexUnfair`) and weak fairness of `go0` alone (`mutexHalfFair`)
have fair lassos, so the generated certificate is rejected. -/
theorem mutexUnfair_not_certified : mutexUnfair.liveCertified = false := by native_decide

theorem mutexHalfFair_not_certified : mutexHalfFair.liveCertified = false := by native_decide

end Fixtures.MachineMutex
