import Fixtures.Replay
import Fixtures.Numbers

/-! Cases of `Fixtures.Numbers` (`Int` and fixed-width integers), replayed in
every language (`Fixtures.Replay`). -/

namespace Fixtures.Replay.Numbers

open Fixtures.Replay Fixtures.Numbers

@[leanto] def cases : List Case := [
  -- `Int` `/` and `%` are Euclidean, and zero-safe
  case% divMod 7 2, case% divMod (-7) 2, case% divMod 7 (-2), case% divMod (-7) (-2), case% divMod (-6) 3,
  case% divMod 5 0, case% divMod (-5) 0,
  -- `Int` arithmetic and conversions
  case% intOps 3 4, case% clampToNat (-3), case% clampToNat 3, case% absDiff 3 10, case% isNeg (-1),
  case% isNeg 0, case% sign (-5), case% sign 0, case% sign 9,
  -- `UIntN` wraps modulo 2^N
  case% wrap64 (2 ^ 63) 2, case% wrap64 (2 ^ 64 - 1) 1, case% wrap8 3 5, case% mix 0xFFFFFFFF,
  case% u8ToNat 255, case% natToU16 70000, case% udiv 7 0
]

end Fixtures.Replay.Numbers
