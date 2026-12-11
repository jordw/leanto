import Leanto

/-! `Array.modify` inside loops (Rust audit R7): Lean's own `modify`, inlined into the loop's
specialisation, stores `unsafeCast ()` in the slot while the function runs; the generated code must not (`b.set(&i, ())` did not compile in Rust). Replayed as `modify.*` (tests/vectors/Cases.lean). -/

namespace Fixtures.Modify

@[leanto_cost_lint "deliberate Array.modify-in-a-loop case (Rust audit R7); Array.modify always copies"] def modifyLoop (n : Nat) : Array Nat := Id.run do
  let mut arr := Array.replicate n 0
  for i in [0:n] do
    arr := arr.modify i (· + i + 1)
  return arr

/-- Twice per index, with an index past the end (no change), on strings. -/
@[leanto_cost_lint "deliberate Array.modify-in-a-loop case (Rust audit R7); Array.modify always copies"] def modifyStrs (n : Nat) : Array String := Id.run do
  let mut arr := ((List.range n).map toString).toArray
  for i in [0:n + 1] do
    arr := arr.modify i (· ++ "!")
    arr := arr.modify (n - i) (· ++ "?")
  return arr

def runModify (w : String) (n : Nat) : String :=
  match w with
  | "nats" => toString (modifyLoop n)
  | "strs" => toString (modifyStrs n)
  | _ => "bad which"

end Fixtures.Modify
