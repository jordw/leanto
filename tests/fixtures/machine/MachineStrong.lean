import Leanto

/-! Strong fairness for liveness in `leanto check` (Leanto/Machine.lean,
proposals/machine-liveness.md). Two flags `a` and `b` that the environment
flips for ever (`ta`, `tb`, always enabled) and a goal `done`, reached by
`f1` only while `a` is clear and by `f2` only while `b` is clear: each is
enabled only intermittently. Weak fairness of `f1` and `f2` assumes
nothing (neither is enabled from some point on, in the run that keeps
flipping), so `lockWeak` fails `eventuallyDone` with a lasso. Strong
fairness of both (`lockStrong`) holds: whichever flag is flipped, the
family it clears is enabled infinitely often. Strong fairness of `f1`
alone holds too (`lockStrongF1`), of `f2` alone does not: a run that
flips only `a` while `b` is set never enables `f2` (`lockStrongF2`).
`tests/machine/strong.sh` compares `leanto check` with Lean's own output;
`tests.fixtures.machine.MachineStrongCert` proves the passes. -/

namespace Fixtures.MachineStrong

open Leanto

structure St where
  a : Bool
  b : Bool
  done : Bool
  deriving Repr, DecidableEq, Hashable, EncodeJson, DecodeJson

inductive In where
  | ta
  | tb
  | f1
  | f2
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

def step (s : St) (i : In) : Option St :=
  match i with
  | .ta => some { s with a := !s.a }
  | .tb => some { s with b := !s.b }
  | .f1 => if !s.done && !s.a then some { s with done := true } else none
  | .f2 => if !s.done && !s.b then some { s with done := true } else none

def start : St := ⟨true, true, false⟩

/-- `◇done`, and once both flags are set, `done` follows. -/
def props : List (Liveness St) :=
  [⟨"eventuallyDone", fun s => s.done, none⟩,
   ⟨"doneAfterBusy", fun s => s.done, some fun s => s.a && s.b⟩]

def base : Machine St In where
  init := start
  step := step
  inputs := [.ta, .tb, .f1, .f2]
  settled s := s.done
  live := props

/-- Strong fairness of `f1` and `f2`: holds (a nested cut: `f1`'s states,
then `f2`'s). -/
@[leanto_machine] def lockStrong : Machine St In :=
  { base with strong := [⟨"f1", (· == .f1)⟩, ⟨"f2", (· == .f2)⟩] }

/-- Weak fairness of `ta` (`a` changes for ever) and strong fairness of
`f1`: holds. -/
@[leanto_machine] def lockMixed : Machine St In :=
  { base with fair := [⟨"ta", (· == .ta)⟩], strong := [⟨"f1", (· == .f1)⟩] }

/-- Weak fairness of `f1` and `f2`: not enough, they are never enabled for
good. -/
@[leanto_mutant (of := lockStrong) (fails := "eventuallyDone")] def lockWeak : Machine St In :=
  { base with fair := [⟨"f1", (· == .f1)⟩, ⟨"f2", (· == .f2)⟩] }

/-- Strong fairness of `f1` alone: fails, `a` stays set and `f1` is never
enabled. -/
@[leanto_mutant (of := lockStrong) (fails := "eventuallyDone")] def lockStrongF1 : Machine St In :=
  { base with strong := [⟨"f1", (· == .f1)⟩] }

/-- Strong fairness of `f2` alone: fails, `b` stays set and `f2` is never
enabled. -/
@[leanto_mutant (of := lockStrong) (fails := "eventuallyDone")] def lockStrongF2 : Machine St In :=
  { base with strong := [⟨"f2", (· == .f2)⟩] }

end Fixtures.MachineStrong
