import Fixtures.Replay
import Fixtures.Classes

/-! Cases of `Fixtures.Classes` (instances as dictionaries, native code for
builtin instances), replayed in every language (`Fixtures.Replay`). A
dictionary that host code builds itself stays in tests/<lang>/classes*. -/

namespace Fixtures.Replay.Classes

open Fixtures.Replay Fixtures.Classes

instance : Enc Ordering := ⟨fun | .lt => "lt" | .eq => "eq" | .gt => "gt"⟩

/-- `countEq` at `String`: a monomorphic call the Core IR checker
(tests/ir/Eval.lean) reads. -/
def countEqStr (x : String) (xs : List String) : Nat := countEq x xs

@[leanto] def cases : List Case := [
  case% sameAmount ⟨5⟩ ⟨5⟩, case% sameAmount ⟨5⟩ ⟨6⟩,
  case% countMoney ⟨1⟩ [⟨1⟩, ⟨2⟩, ⟨1⟩], case% countNat 3 [3, 3, 4], case% countEqStr "x" ["x", "y", "x"],
  case% total [1, 2, 3], case% total [], case% totals [1, 2],
  case% hasSku ["a", "b"] "b", case% hasSku ["a", "b"] "c", case% larger 3 7,
  case% order 1 2, case% order 2 2, case% order 3 2
]

end Fixtures.Replay.Classes
