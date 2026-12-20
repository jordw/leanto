import Leanto

/-! Fixture for `tests/machine/check-hardening.sh`: a machine in a module
that also holds (a) its certificate theorem and a lifting theorem built
only from it, (b) an unrelated theorem proved by `native_decide`, and
(c) a `Spec` proved through the certificate. `leanto check` must exempt
(a), report (b), and report the spec in (c) as proved by `native_decide`
(compiler-trusted) — a failure, not a standard-axioms-only pass. -/

namespace Fixtures.CheckHardening

open Leanto

/-- The counter's value, at most 4 in every reachable state. -/
@[leanto] structure Counter where
  n : Nat
  deriving BEq, Hashable, Repr, DecidableEq, EncodeJson, DecodeJson

instance : LawfulBEq Counter where
  eq_of_beq h := by
    rename_i a b
    obtain ⟨n⟩ := a
    obtain ⟨m⟩ := b
    have h2 : (n == m) = true := h
    rw [beq_iff_eq] at h2
    subst h2; rfl
  rfl := by
    intro a
    obtain ⟨n⟩ := a
    show (n == n) = true
    simp

/-- The bounded inputs: add one, add two. -/
inductive In where
  | add1
  | add2
  deriving Repr, BEq, DecidableEq, EncodeJson, DecodeJson

/-- One step, guarded: an input that would pass 4 is not enabled. -/
@[leanto] def step (s : Counter) (i : In) : Option Counter :=
  match i with
  | .add1 => if s.n < 4 then some ⟨s.n + 1⟩ else none
  | .add2 => if s.n + 2 ≤ 4 then some ⟨s.n + 2⟩ else none

/-- The counter machine (bounded model: inputs `add1`/`add2` only). -/
@[leanto_machine] def counter : Machine Counter In where
  init := ⟨0⟩
  step := step
  inputs := [.add1, .add2]
  invariants := [⟨"atMostFour", fun s => s.n ≤ 4⟩]
  settled s := s.n == 4

/-- The certificate, discharged by `native_decide` (compiler-trusted). -/
theorem counter_certified : counter.certified = true := by native_decide

/-- A lifting theorem built only from the certificate: exempt. -/
theorem counter_invariants (s : Counter) (hr : counter.Reachable s) : counter.AllInvariants s :=
  counter.invariant_of_certified counter_certified hr

/-- An unrelated `native_decide` theorem in a machine module: not a
machine certificate and not built from one, so reported. -/
theorem unrelated_native : (2 : Nat) = 2 := by native_decide

/-- The spec the certificate proves (through the lifting theorem). -/
def Spec.allInv : Prop := ∀ s, counter.Reachable s → counter.AllInvariants s

/-- Its proof uses the certificate's `native_decide`: the spec is
reported as proved by `native_decide` (compiler-trusted), and fails. -/
theorem allInv_proved : Spec.allInv :=
  fun s hr => counter_invariants s hr

end Fixtures.CheckHardening
