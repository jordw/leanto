import Fixtures.Replay
import Fixtures.Float

/-! Cases of `Fixtures.Float` (`Float`: IEEE-754 binary64), replayed in
every language (`Fixtures.Replay`). The edges Lean's runtime is defined by:
NaN, ±Inf, ±0, ties-to-even rounding, division by zero, truncation, and
`Float.toString` (C `%f`), which the fixtures' `Enc` writes. -/

namespace Fixtures.Replay.Float

open Fixtures.Replay Fixtures.Float

@[leanto] def cases : List Case := [
  -- arithmetic and specials
  case% add 1.0 2.0, case% add 0.1 0.2, case% add (1.0) (-1.0), case% add (1e308) (1e308),
  case% sub 1.0 1.0, case% sub 0.1 0.3, case% sub (1.0) (1e16),
  case% mul 1.5 2.0, case% mul (1e200) (1e200), case% mul 0.1 0.2,
  case% div 1.0 2.0, case% div 1.0 0.0, case% div (-1.0) 0.0, case% div 0.0 0.0,
  case% div (-0.0) 0.0, case% div 1.0 (-0.0),
  case% neg 1.5, case% neg 0.0, case% neg (-0.0), case% neg (1e308),
  case% abs (-1.5), case% abs (-0.0), case% abs (1e300),
  -- `Float.minimum`/`maximum`: NaN propagates, -0 < +0
  case% minf 1.0 2.0, case% minf 2.0 1.0, case% minf (-0.0) 0.0, case% minf 0.0 (-0.0),
  case% maxf (-0.0) 0.0, case% maxf 0.0 (-0.0), case% minf (1.0) (0.0 / 0.0),
  case% maxf (0.0 / 0.0) (1.0), case% minf (1.0 / 0.0) 0.0, case% maxf (-(1.0 / 0.0)) (-1e308),
  case% sqrt 2.0, case% sqrt 4.0, case% sqrt (-1.0), case% sqrt 0.0,
  case% pow 2.0 10.0, case% pow 2.0 (-1.0), case% pow (-2.0) 3.0, case% pow 1.0 (0.0 / 0.0),
  case% pow (0.0) (-1.0), case% pow 0.0 0.0, case% pow 16.0 0.5, case% pow 2.0 1024.0,
  -- floor, ceil, round (C's: half away from zero)
  case% floor 1.5, case% floor (-1.5), case% floor 0.0, case% floor (-0.0),
  case% floor (1.0 / 0.0), case% floor (5e-324), case% floor 1e300,
  case% ceil 1.5, case% ceil (-1.5), case% ceil (-0.0), case% ceil (5e-324),
  case% round 2.5, case% round (-2.5), case% round 0.5, case% round (-0.5), case% round 0.0,
  -- predicates
  case% isNaN (0.0 / 0.0), case% isNaN (1.0 / 0.0), case% isNaN 1.0,
  case% isInf (1.0 / 0.0), case% isInf (-(1.0 / 0.0)), case% isInf 1e308, case% isInf (1e308 * 2),
  case% isFinite 1.0, case% isFinite (1.0 / 0.0), case% isFinite (0.0 / 0.0), case% isFinite (5e-324),
  -- truncating conversions (to zero; NaN and negatives to 0; clamp to the range)
  case% toU8 3.7, case% toU8 (-3.7), case% toU8 255.9, case% toU8 300.0, case% toU8 (0.5),
  case% toU16 65535.9, case% toU16 1e6, case% toU16 (-0.0), case% toU16 (0.0 / 0.0),
  case% toU32 4.0e9, case% toU32 (1e300), case% toU32 (-1.0),
  case% toU64 3.7, case% toU64 123.999, case% toU64 (-0.5), case% toU64 (0.5), case% toU64 (0.0 / 0.0),
  case% toU64 1e30, case% toU64 (-(pow2 63)), case% toU64 (sub (pow2 64) 2048.0),
  case% toU64 (sub (pow2 64) 1024.0), case% toU64 (1e300), case% toU64 9007199254740993.0,
  case% toU64 (pow2 52), case% toU64 (add (pow2 63) 2048.0), case% toU64 (pow2 1024),
  -- nearest-even to Float from Nat/Int, overflow to Inf
  case% ofNat 5, case% ofNat 9007199254740993, case% ofNatBits 9007199254740993, case% ofNatBits 9007199254740991,
  case% ofNatBits (2 ^ 1024), case% ofNatBits 0, case% ofNatBits 4503599627370495,
  case% ofNatBits 4503599627370496, case% ofNatBits (2 ^ 53 + 1), case% ofNatBits (2 ^ 64 + 1),
  case% ofNatBits (2 ^ 64 - 1), case% ofNatBits (2 ^ 64), case% ofNatBits 70368744177663,
  case% ofNatBits (3 ^ 65), case% ofNatBits 123456789012345678901234567890,
  case% ofNatBits (2 ^ 100 + 1), case% ofNatBits (2 ^ 200),
  case% ofInt (-5), case% ofInt (-9007199254740993), case% ofInt 0, case% ofInt (-(2 ^ 1024)),
  case% ofScientificBits 25 1 1, case% ofScientificBits 25 0 1, case% ofScientificBits 1 0 300,
  case% ofScientificBits 5 1 324, case% ofScientificBits 9007199254740993 0 0, case% ofScientificBits 1 1 23,
  case% ofScientificBits 123456789012345678901234567890 0 0, case% ofScientificBits 1 1 45,
  -- comparisons: IEEE equality (NaN != NaN, +0 == -0)
  case% eq 1.0 1.0, case% eq 1.0 2.0, case% eq (0.0 / 0.0) (0.0 / 0.0), case% eq 0.0 (-0.0),
  case% eq 0.1 0.3, case% ne 1.0 1.0, case% ne (0.0 / 0.0) (0.0 / 0.0), case% ne 0.0 (-0.0),
  case% lt 1.0 2.0, case% lt 2.0 1.0, case% lt (0.0 / 0.0) 1.0, case% lt 1.0 (0.0 / 0.0),
  case% lt 0.0 (-0.0), case% lt (-0.0) 0.0, case% lt (1.0 / 0.0) (1.0 / 0.0),
  case% le 1.0 1.0, case% le (0.0 / 0.0) (0.0 / 0.0), case% le (1.0 / 0.0) (1.0 / 0.0),
  case% le (-(1.0 / 0.0)) (-1e300), case% le (1e300) (1.0 / 0.0),
  -- `Float.toString` (C %f): six decimals, ties to even, `NaN`/`inf`/`-0.000000`
  case% toStr 1.5, case% toStr (-1.5), case% toStr 0.0, case% toStr (-0.0),
  case% toStr (0.1), case% toStr (1.0 / 3.0), case% toStr (0.0 / 0.0),
  case% toStr (1.0 / 0.0), case% toStr (-(1.0 / 0.0)),
  case% toStr 0.0078125, case% toStr (-0.0078125), case% toStr 999999.9999995,
  case% toStr 999999.9999999, case% toStr 123456789.123456789, case% toStr 5e-324,
  case% toStr 1e300, case% toStr (1e308 * 2), case% toStr (9007199254740993.0),
  case% toStr (add (pow2 52) 1.0), case% toStr (pow2 64), case% toStr 1e-7,
  case% toStr (1e21), case% toStr (1.5e-300), case% toStr 12345678901234567890.0,
  case% toStr (sub (pow2 53) 1.0), case% toStr 2199023255552.5, case% toStr 4503599627370495.5,
  -- bits round-trip and literals' exact bits
  case% bits 1.0, case% bits (-0.0), case% bits (0.0 / 0.0), case% bits (5e-324),
  case% bits (1e300), case% bits (0.1), case% fromBits 4613937818241073152,
  case% fromBits 9223372036854775808, case% fromBits 18446744073709551615, case% fromBits 0,
  case% fromBits 1, case% fromBits 9218868437227405312, case% fromBits 18444492273895866368
]

end Fixtures.Replay.Float
