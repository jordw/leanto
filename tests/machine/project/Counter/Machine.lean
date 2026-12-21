import Leanto
import Counter.Api

/-! Machines beside the `Counter` model, for `tests/machine/machines-cmd.sh`
(the machines convention: `<Model>/Machine.lean`, discovered like
`Api.lean` finds models). Expected/holds/fails verdicts are Lean's own
(`tests/machine/MachinesCmdAnswers.lean` runs the same checks). -/

namespace Counter

open Leanto

/-- The inputs: add one, add two. -/
inductive In where
  | add1
  | add2
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

/-- Climb to 4 by ones and twos and settle there (routine tier). -/
@[leanto_machine] def counter : Machine Nat In where
  init := doubled 0
  step s i := match i with
    | .add1 => if s < 4 then some (s + 1) else none
    | .add2 => if s + 2 ≤ 4 then some (s + 2) else none
  inputs := [.add1, .add2]
  invariants := [⟨"atMostFour", fun s => s ≤ 4⟩]
  settled s := s == 4

/-- The one input: step up. -/
inductive Up where
  | up
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

/-- `heldDeployRestarts`: after the deploy is held (state 1), it restarts
(state 2). The good machine always steps up to 2 and stops there. -/
@[leanto_machine] def deployWait : Machine Nat Up where
  init := 0
  step s _ := if s < 2 then some (s + 1) else none
  inputs := [.up]
  invariants := [⟨"atMostTwo", fun s => s ≤ 2⟩]
  settled s := s == 2
  live := [⟨"heldDeployRestarts", fun s => s == 2, some fun s => s == 1⟩]

/-- The broken variant: the step stalls at the held state 1, so
`heldDeployRestarts` fails with a lasso (the machine stops there).
A mutant: the check passes only if it fails exactly that way. -/
@[leanto_mutant (of := deployWait) (fails := "liveness:heldDeployRestarts")] def deployWaitBroken : Machine Nat Up where
  init := 0
  step s _ := if s < 1 then some (s + 1) else none
  inputs := [.up]
  invariants := [⟨"atMostTwo", fun s => s ≤ 2⟩]
  settled s := 1 ≤ s
  live := [⟨"heldDeployRestarts", fun s => s == 2, some fun s => s == 1⟩]

/-- The extended tier: a counter to 12, run only with `--tier extended`. -/
@[leanto_machine (tier := extended)] def counterExtended : Machine Nat In where
  init := 0
  step s i := match i with
    | .add1 => if s < 12 then some (s + 1) else none
    | .add2 => if s + 2 ≤ 12 then some (s + 2) else none
  inputs := [.add1, .add2]
  invariants := [⟨"atMostTwelve", fun s => s ≤ 12⟩]
  settled s := s == 12

end Counter
