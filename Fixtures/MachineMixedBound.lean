import Leanto

/-! A mixed SCC entered at a bound state, for liveness at the bound
(`Leanto.Machine`, proposals/machine-liveness.md): `inc` clamps at 3
(so 3 self-loops on `inc` and is the only `atBound` state), while `back`
toggles 3 and 4. States 3 and 4 therefore form one strongly connected
component, half of it at the bound. The property is leads-to from the
bound state 3 itself, so the search enters the component at 3; its
cycle must still visit the non-bound state 4, and the property FAILs
for real. A search that classified the component (or the entry state)
as at-bound would wrongly report INCONCLUSIVE here.
`tests/machine/boundmore.sh` compares `leanto check` with Lean's own
output (`tests/machine/BoundMoreAnswers.lean`). -/

namespace Fixtures.MachineMixedBound

open Leanto

/-- Increment (clamped at 3), and toggle between 3 and 4. -/
inductive In where
  | inc
  | back
  deriving Repr, BEq, DecidableEq, EncodeJson, DecodeJson

/-- `inc` from 4 clamps back to 3; `back` is enabled only at 3 and 4. -/
@[leanto] def step (s : Nat) (i : In) : Option Nat :=
  match i with
  | .inc => some (min (s + 1) 3)
  | .back => if s == 3 then some 4 else if s == 4 then some 3 else none

/-- 0, 1, 2, 3 at the bound, toggling 3 and 4 for ever. -/
@[leanto_machine] def mixedBound : Machine Nat In where
  init := 0
  step := step
  inputs := [.inc, .back]
  invariants := [⟨"atMostFour", fun s => s ≤ 4⟩]
  settled s := s == 4
  live := [⟨"beyondFour", fun s => 5 ≤ s, some fun s => s == 3⟩]
  atBound s := s == 3

end Fixtures.MachineMixedBound
