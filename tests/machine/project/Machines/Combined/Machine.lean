import Leanto

/-! A machine combining models (or standing alone) at
`Machines/<Name>/Machine.lean`, for `tests/machine/machines-cmd.sh`.
`sweep` is routine; `toggleSym` uses a symmetry reduction (the constant
`canon`, audited against the two actions) over two states. -/

namespace Machines.Combined

open Leanto

/-- The inputs: add one, add two. -/
inductive In where
  | add1
  | add2
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

/-- Climb to 3 and settle (routine tier). -/
@[leanto_machine] def sweep : Machine Nat In where
  init := 0
  step s i := match i with
    | .add1 => if s < 3 then some (s + 1) else none
    | .add2 => if s + 2 ≤ 3 then some (s + 2) else none
  inputs := [.add1, .add2]
  invariants := [⟨"atMostThree", fun s => s ≤ 3⟩]
  settled s := s == 3

/-- The one input: tick. -/
inductive Tick where
  | tick
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

/-- Toggle between two states; `canon` is constant, and the audit lists
the toggles (identity and swap) it is constant on. -/
@[leanto_machine] def toggleSym : Machine Bool Tick where
  init := false
  step s _ := some (!s)
  inputs := [.tick]
  invariants := [⟨"trivial", fun _ => true⟩]
  settled _ := true
  canon := some (fun _ => false)
  symAudit := [⟨id, id⟩, ⟨fun s => !s, id⟩]

end Machines.Combined
