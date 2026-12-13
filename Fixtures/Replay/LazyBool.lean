import Fixtures.Replay
import Fixtures.LazyBool

/-! Cases of `Fixtures.LazyBool` (short-circuit `&&` and `||`), replayed in
every language (`Fixtures.Replay`): Lean's own results. The empty list is an
operand Lean never reads when the other operand decides the result, so these
pass only when the evaluator is lazy too. -/

namespace Fixtures.Replay.LazyBool

open Fixtures.Replay Fixtures.LazyBool

@[leanto] def cases : List Case := [
  case% orElseHead true [], case% orElseHead true [false],
  case% orElseHead false [true], case% orElseHead false [false],
  case% andHead false [], case% andHead false [true],
  case% andHead true [true], case% andHead true [false],
]

end Fixtures.Replay.LazyBool
