import Fixtures.Replay
import Fixtures.IntN

/-! Cases of `Fixtures.IntN` (`Int8`..`Int64`, `ISize`: signed fixed-width
integers), replayed in every language (`Fixtures.Replay`). The edges Lean's
runtime is defined by: wraparound on overflow, twos-complement truncating `/`
and `%` (sign of the dividend, by-zero results), shift-by-`smod`-width,
sign extension on widening, and the boundaries. -/

namespace Fixtures.Replay.IntN

open Fixtures.Replay Fixtures.IntN

-- a `Float` `NaN` (the one Lean has): `nan` is `Fixtures.Float.nan`
private def nan : Float := _root_.Float.nan

@[leanto] def cases : List Case := [
  -- ofNat/ofInt wrap modulo 2^bits
  case% ofNat8 53, case% ofNat8 0, case% ofNat8 128, case% ofNat8 129, case% ofNat8 255,
  case% ofNat8 300, case% ofNat8 256, case% ofNat8 200, case% ofNat8 127,
  case% ofInt8 0, case% ofInt8 127, case% ofInt8 128, case% ofInt8 129, case% ofInt8 (-1),
  case% ofInt8 (-2), case% ofInt8 (-128), case% ofInt8 (-129), case% ofInt8 (-200), case% ofInt8 200,
  case% ofInt8 255, case% ofInt8 (-256), case% ofInt16 300, case% ofInt16 (-300), case% ofInt16 32767,
  case% ofInt16 32768, case% ofInt16 (-32768), case% ofInt32 70000, case% ofInt32 (-70000),
  case% ofInt64 9223372036854775807, case% ofInt64 9223372036854775808, case% ofInt64 (-9223372036854775808), case% ofInt64 (-9223372036854775809),
  -- toInt / toNat
  case% toInt8 0, case% toInt8 127, case% toInt8 (-128), case% toInt8 (-1),
  case% toNat8 7, case% toNat8 (-1), case% toNat8 (-128), case% toNat16 (-1), case% toNat64 (-1),
  -- wraparound on add/sub/mul
  case% add8 127 1, case% add8 (-128) (-1), case% add8 (-128) (-128), case% add8 100 100,
  case% sub8 (-128) 1, case% sub8 127 (-128), case% sub8 0 1, case% sub8 5 10,
  case% mul8 100 3, case% mul8 100 2, case% mul8 (-8) 16, case% mul8 2 6, case% mul8 3 3,
  case% add16 32767 1, case% add16 (-32768) (-1), case% add16 30000 30000,
  case% add64 max64 1, case% add64 min64 (-1), case% add64 9223372036854775807 1,
  case% mul64 3037000500 3037000500, case% sub64 (-9223372036854775808) 1,
  -- truncating division / modulo: sign of the dividend
  case% div8 7 2, case% div8 (-7) 2, case% div8 7 (-2), case% div8 (-7) (-2),
  case% mod8 7 2, case% mod8 (-7) 2, case% mod8 7 (-2), case% mod8 (-7) (-2),
  case% div8 5 0, case% mod8 5 0, case% mod8 (-5) 0, case% div8 0 0, case% mod8 0 0,
  case% div8 (-128) (-1), case% mod8 (-128) (-1), case% div8 (-128) 2, case% mod8 (-128) 2,
  case% div8 127 (-1), case% div16 (-7) 2, case% mod16 (-7) 2, case% div16 (-32768) (-1),
  case% div32 (-5) 3, case% mod32 (-5) 3, case% div32 (-5) (-3), case% mod32 (-5) (-3), case% div32 (-2147483648) (-1),
  case% div64 (-9223372036854775808) (-1), case% mod64 (-9223372036854775808) (-1),
  case% div64 (-7) 3, case% mod64 (-7) 3, case% div64 9223372036854775807 (-1),
  -- neg / abs (wrap at min)
  case% neg8 5, case% neg8 (-5), case% neg8 (-128), case% neg8 127, case% neg8 0,
  case% abs8 (-5), case% abs8 5, case% abs8 (-128), case% abs8 (-1), case% abs8 0,
  -- pow wraps each multiply
  case% pow8 2 0, case% pow8 2 8, case% pow8 2 7, case% pow8 (-2) 3, case% pow8 (-2) 4,
  case% pow8 3 4, case% pow8 (-3) 3, case% pow8 10 3, case% pow8 1 100, case% pow8 0 0,
  -- bitwise on the twos-complement bits
  case% land8 0 (-1), case% land8 (-1) 127, case% lor8 16 1, case% xor8 (-1) 1, case% xor8 255 (-1),
  case% not8 0, case% not8 (-1), case% not8 1, case% not8 (-128),
  -- shifts move by (amount smod bits): a negative amount, and past the width
  case% shl8 1 0, case% shl8 1 7, case% shl8 1 8, case% shl8 1 (-1), case% shl8 1 (-9),
  case% shl8 64 2, case% shl8 (-128) 1, case% shl8 (-1) 5, case% shl8 1 40,
  case% shr8 (-16) 2, case% shr8 (-1) 1, case% shr8 (-128) 7, case% shr8 64 0,
  case% shr8 1 (-1), case% shr8 100 (-9), case% shr16 (-1) 1, case% shr16 (-32768) 15, case% shr16 32767 8,
  case% shr64 (-1) 1, case% shr64 (-9223372036854775808) 63, case% shr64 9223372036854775807 32,
  -- signed comparisons
  case% eq8 127 127, case% eq8 127 (-1), case% eq8 (-128) (-128), case% eq8 0 (-128),
  case% lt8 (-1) 0, case% lt8 0 (-1), case% lt8 (-128) 127, case% lt8 127 (-128), case% lt8 0 0,
  case% le8 (-128) (-128), case% le8 127 127, case% le8 127 126, case% le8 (-129) 127,
  case% lt16 (-1) 1, case% lt16 32767 (-32768), case% lt32 1 (-1), case% lt64 (-1) 1,
  case% lt64 9223372036854775807 (-9223372036854775808),
  -- inter-width conversions
  case% widen8to16 (-1), case% widen8to16 127, case% widen8to16 (-128), case% widen8to64 (-1), case% widen8to64 (-128),
  case% trunc16to8 255, case% trunc16to8 256, case% trunc16to8 300, case% trunc16to8 (-129), case% trunc16to8 (-128),
  case% trunc32to8 128, case% trunc32to8 (-129), case% trunc64to16 70000, case% trunc64to16 (-70000),
  -- to/from UIntN (bit reinterpretation)
  case% uintToInt8 200, case% uintToInt8 0, case% uintToInt8 255, case% uintToInt8 127, case% uintToInt8 128,
  case% intToUint8 (-1), case% intToUint8 (-128), case% intToUint8 127, case% intToUint16 (-1), case% intToUint16 (-128),
  case% uint16ToInt8 200, case% uint16ToInt8 65280,
  -- to/from Float: exact for the small widths, nearest for Int64
  case% toFloat8 (-5), case% toFloat8 127, case% toFloat16 (-1), case% toFloat16 32767,
  case% toFloat32 70000, case% toFloat32 (-70000), case% toFloat32 16777217,
  case% toFloat64 (-1), case% toFloat64 9007199254740991, case% toFloat64 (-9007199254740991),
  case% toFloatBits64 9007199254740993, case% toFloatBits64 max64, case% toFloatBits64 min64,
  case% toFloat8 300, case% toFloat16 (-300), case% toFloat32 2147483647, case% toFloat64 (-9223372036854775808),
  -- Float.toIntN: truncate toward zero, NaN -> 0, clamp to the range
  case% fromFloat8 3.7, case% fromFloat8 (-3.7), case% fromFloat8 127.9, case% fromFloat8 (-129.0),
  case% fromFloat8 1e30, case% fromFloat8 (-1e30), case% fromFloat8 nan, case% fromFloat8 (-0.5), case% fromFloat8 0.5,
  case% fromFloat8 127.2, case% fromFloat8 127.8, case% fromFloat8 (-128.0), case% fromFloat8 0.0, case% fromFloat8 (-0.0),
  case% fromFloat16 (-32769.0), case% fromFloat16 1e30, case% fromFloat16 (-32768.5), case% fromFloat16 65535.0,
  case% fromFloat32 (-2147483800.0), case% fromFloat32 1e30, case% fromFloat32 (-1.0),
  case% fromFloat64 9.007199254740992e15, case% fromFloat64 (-9.223372036854776e18), case% fromFloat64 1e300,
  case% fromFloat64 (-1e300), case% fromFloat64 0.0, case% fromFloat64 (-0.0), case% fromFloat64 5.0,
  case% fromFloat64 (-9223372036854775808.0), case% fromFloat64 9223372036854775807.0,
  -- the boundaries (min/max of Int8..Int64)
  case% max8, case% min8, case% max16, case% min16, case% max64, case% min64
]

end Fixtures.Replay.IntN