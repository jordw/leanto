import Leanto

/-! Translation validation (`leanto gen --validate`, Leanto/Validate.lean): the
exported functions here are proved equal to their plain IR's transcription
(`twice`, `gap`, `sumList`, `triangle`), and one is refused by the printer
(`total`: a lambda), so its doc comment says tested only. `tests/validate/run.sh`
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

/-- A lambda: the printer refuses it, so the label says tested only. -/
@[leanto] def total (xs : List Nat) : Nat := xs.foldl (fun acc x => acc + x) 0

end Fixtures.Validate
