import Leanto

/-! Translation validation (`leanto gen --validate`, Leanto/Validate.lean): the
exported functions here are proved equal to their plain IR's transcription
(`twice`, `gap`, `sumList`, `triangle`, `total`: a lambda), and one is refused
by the printer (`bumpUSize`: a `USize` signature), so its doc comment says tested only. `tests/validate/run.sh`
checks the labels in all six languages; `tests/validate/Mutant.lean` checks that a
wrong transcription of `gap` is not proved. -/

namespace Fixtures.Validate

@[leanto] def twice (n : Nat) : Nat := n + n

/-- Truncated subtraction: the transcription must keep `-` as Lean's `Nat.sub`. -/
@[leanto] def gap (a b : Nat) : Nat := a - b

/-- Structural recursion on a list. -/
@[leanto] def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- Recursion on a number, with the unfolding a proof needs. -/
@[leanto] def triangle : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + triangle n

/-- A lambda: transcribed (proofs-0.8 M2), so proved. -/
@[leanto] def total (xs : List Nat) : Nat := xs.foldl (fun acc x => acc + x) 0

/-- A `USize` signature: the printer refuses it (USize is lowered as uint 64), so the label says tested only. -/
@[leanto] def bumpUSize (n : USize) : USize := n + 1

end Fixtures.Validate
