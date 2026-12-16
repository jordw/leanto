import Leanto

/-! Translation validation of a `for` loop over a range kept in place (a
`var` and a `loop` at the end of the body): the transcription prints the loop
as a recursive definition of its own, `f.loopv1_ir`, and `forIn_range` /
`forIn'_range` (Correctness/Validate/Hints.lean) relate it to the source's
loop. `tests/validate/Mutant.lean` checks that each is proved, and that a
wrong transcription of each is not. Not in the `Fixtures` root: a module of
its own. -/

namespace Fixtures.ValidateLoop

/-- `for h : k in …` with the index's bound from the range, and an assignment
in one arm of a `match` only (Examples.Raft.mergeEntries' shape). -/
@[leanto] def merge (log : Array Nat) (off : Nat) (xs : Array Nat) : Array Nat := Id.run do
  let mut log := log
  for h : k in [0:xs.size] do
    let x := xs[k]
    match log[off + k]? with
    | some old => if old != x then log := (log.extract 0 (off + k)).push x
    | none => log := log.push x
  return log

/-- `for i in …` with no membership proof, and an `if` with no `else`
(Examples.RaftKit.Audit.onQuiesced' shape). -/
@[leanto] def countZeros (xs : Array Nat) (n : Nat) : Nat := Id.run do
  let mut c := 0
  for i in [0:n] do
    if xs.getD i 0 == 0 then
      c := c + i
  return c

end Fixtures.ValidateLoop
