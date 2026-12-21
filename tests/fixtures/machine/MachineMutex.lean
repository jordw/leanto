import Leanto

/-! A two-process mutex by strict turns, for liveness in `leanto check`
(Leanto/Machine.lean, proposals/machine-liveness.md). Process `p` goes
idle → trying → critical (only when it is `p`'s turn) → idle, handing the
turn over. Process 1 may also `nap` while idle, forever if the scheduler
lets it. Without fairness, process 0 can wait for its turn while process 1
naps: `mutexUnfair` fails `noStarvation0` (and `enters0`) with a lasso,
so it is tagged `@[leanto_mutant]` of `mutexFair`. With weak fairness
of each process's `go` (`mutexFair`) both hold.
`tests/machine/live.sh` compares `leanto check` with Lean's own output. -/

namespace Fixtures.MachineMutex

open Leanto

inductive Pc where
  | idle
  | trying
  | crit
  deriving Repr, BEq, Hashable, DecidableEq, EncodeJson, DecodeJson

structure St where
  pc0 : Pc
  pc1 : Pc
  turn : Nat
  deriving Repr, DecidableEq, Hashable, EncodeJson, DecodeJson

inductive In where
  | go0
  | go1
  | nap1
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

/-- Process `p`'s next step, from its own counter `pc` and the turn. -/
@[leanto] def advance (pc : Pc) (turn p : Nat) : Option (Pc × Nat) :=
  match pc with
  | .idle => some (.trying, turn)
  | .trying => if turn == p then some (.crit, turn) else none
  | .crit => some (.idle, 1 - p)

@[leanto] def step (s : St) (i : In) : Option St :=
  match i with
  | .go0 => (advance s.pc0 s.turn 0).map fun (pc, t) => { s with pc0 := pc, turn := t }
  | .go1 => (advance s.pc1 s.turn 1).map fun (pc, t) => { s with pc1 := pc, turn := t }
  | .nap1 => if s.pc1 == .idle then some s else none

def start : St := ⟨.idle, .idle, 0⟩

/-- Both properties: process 0 enters its critical section, and once
trying it gets there. -/
def props : List (Liveness St) :=
  [⟨"noStarvation0", fun s => s.pc0 == .crit, some fun s => s.pc0 == .trying⟩,
   ⟨"enters0", fun s => s.pc0 == .crit, none⟩]

/-- Weak fairness of each process's `go` (a `nap` is not a `go`). -/
@[leanto_machine] def mutexFair : Machine St In where
  init := start
  step := step
  inputs := [.go0, .go1, .nap1]
  invariants := [⟨"mutualExclusion", fun s => !(s.pc0 == .crit && s.pc1 == .crit)⟩]
  fair := [⟨"go0", fun i => i == .go0⟩, ⟨"go1", fun i => i == .go1⟩]
  live := props

/-- No fairness: any run goes, including process 1 napping for ever. -/
@[leanto_mutant (of := mutexFair) (fails := "noStarvation0")] def mutexUnfair : Machine St In where
  init := start
  step := step
  inputs := [.go0, .go1, .nap1]
  invariants := [⟨"mutualExclusion", fun s => !(s.pc0 == .crit && s.pc1 == .crit)⟩]
  live := props

/-- Weak fairness of `go0` alone is not enough: with the turn on process 1
and process 1 napping for ever, `go0` is disabled, so that run is fair. -/
@[leanto_mutant (of := mutexFair) (fails := "noStarvation0")] def mutexHalfFair : Machine St In where
  init := start
  step := step
  inputs := [.go0, .go1, .nap1]
  invariants := [⟨"mutualExclusion", fun s => !(s.pc0 == .crit && s.pc1 == .crit)⟩]
  fair := [⟨"go0", fun i => i == .go0⟩]
  live := props

end Fixtures.MachineMutex
