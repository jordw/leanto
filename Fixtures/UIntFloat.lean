import Leanto

/-! `UIntN.toFloat` and `USize.toFloat`: the unsigned fixed-width to-float
conversions (lowered to `float_from_uint8`, …, `float_from_uint64`, and
`USize` to `float_from_uint64`). Replayed in every language by
`Fixtures.Replay.UIntFloat`. -/

namespace Fixtures.UIntFloat

@[leanto] def toFloat8 (x : UInt8) : Float := x.toFloat
@[leanto] def toFloat16 (x : UInt16) : Float := x.toFloat
@[leanto] def toFloat32 (x : UInt32) : Float := x.toFloat
@[leanto] def toFloat64 (x : UInt64) : Float := x.toFloat
@[leanto] def toFloatUSize (x : USize) : Float := x.toFloat

end Fixtures.UIntFloat
