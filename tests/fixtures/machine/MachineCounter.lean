import Leanto

/-! A small correct machine for `leanto check` (0.9, Leanto/Machine.lean):
a counter that climbs to 4 by ones and twos and settles there. Its step is
an ordinary `@[leanto]` function, so `leanto gen` compiles the same step
the checker runs. Run with `leanto check tests.fixtures.machine.MachineCounter`. -/

namespace Fixtures.MachineCounter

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
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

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

/-- The certificate, discharged by `native_decide`: this trusts the Lean
compiler (a generated `…._native.native_decide.ax_…` axiom), unlike leanto's kernel-checked proofs. -/
theorem counter_certified : counter.certified = true := by native_decide

/-- Every invariant on every reachable state of the bounded model. -/
theorem counter_invariants (s : Counter) (hr : counter.Reachable s) : counter.AllInvariants s :=
  counter.invariant_of_certified counter_certified hr

/-- No stuck states: a settled state (`n = 4`) is reachable from every
reachable state of the bounded model, from the two certificates. -/
theorem counter_settled (s : Counter) (hr : counter.Reachable s) : counter.ReachesSettled s :=
  counter.settled_of_certificates
    (by native_decide : counter.checkCertificate counter.bfs.visitedList = true)
    (by native_decide : counter.checkSettleCertificate counter.bfs.visitedList
      (counter.settleDistances counter.bfs.visitedList) = true) hr

end Fixtures.MachineCounter
