import Fixtures.Replay
import Fixtures.Float

/-! Cases of `Fixtures.Float.round` at the boundary just below a half:
`floor(x + 0.5)` double-rounds `0.49999999999999994` (the largest double
below `0.5`) up to `1.0`, where C's `round` (Lean's) gives `0.0`. Expected
values are Lean's, via `round` (`Float.toString`) and `bits`. -/

namespace Fixtures.Replay.FloatRound

open Fixtures.Replay Fixtures.Float

@[leanto] def cases : List Case := [
  case% round 0.49999999999999994, case% round (-0.49999999999999994),
  case% round 0.5, case% round (-0.5), case% round 1.5, case% round (-1.5),
  case% round 2.5, case% round (-2.5),
  case% round 1.4999999999999998, case% round 2.4999999999999996,
  case% round (-1.4999999999999998), case% round (-2.4999999999999996),
  case% round 4503599627370495.5, case% round (-4503599627370495.5),
  case% round 4503599627370496.0, case% round (pow2 52), case% round (pow2 53),
  case% round (sub (pow2 52) 1.0), case% round (add (pow2 52) 0.5),
  case% round nan, case% round inf, case% round (-inf),
  case% round 0.0, case% round (-0.0), case% round 1e300, case% round (-1e300),
  case% bits (round 0.49999999999999994), case% bits (round (-0.49999999999999994)),
  case% bits (round (fromBits 4607182418800017407)),
  case% bits (round (neg (fromBits 4607182418800017407))),
  case% bits (round (fromBits 4607182418800017408)),
  case% bits (round 4503599627370495.5), case% bits (round nan),
  case% bits (round inf), case% bits (round (-inf)), case% bits (round (-0.0))
]

end Fixtures.Replay.FloatRound
