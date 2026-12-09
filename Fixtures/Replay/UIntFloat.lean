import Fixtures.Replay
import Fixtures.UIntFloat

/-! Cases of `Fixtures.UIntFloat` (`UInt8`..`UInt64`, `USize` to `Float`),
replayed in every language (`Fixtures.Replay`). The edges: zero, the largest
value of each width, and values above 2^53 that round to a neighbouring
double (ties to even). -/

namespace Fixtures.Replay.UIntFloat

open Fixtures.Replay Fixtures.UIntFloat

@[leanto] def cases : List Case := [
  case% toFloat8 0, case% toFloat8 1, case% toFloat8 255,
  case% toFloat16 0, case% toFloat16 256, case% toFloat16 65535,
  case% toFloat32 0, case% toFloat32 16777217, case% toFloat32 4294967295,
  case% toFloat64 0, case% toFloat64 9007199254740993, case% toFloat64 9007199254740995,
  case% toFloat64 9223372036854775807, case% toFloat64 18446744073709551615,
  case% toFloatUSize 0, case% toFloatUSize 4294967297, case% toFloatUSize 18446744073709551615
]

end Fixtures.Replay.UIntFloat
