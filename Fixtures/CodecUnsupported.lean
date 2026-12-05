import Leanto

/-! Types whose invariants no decoder can check: `leanto gen` refuses to
write their codecs with a located error (tests/errors/CodecUnsupported.txt),
and generates them with `--no-codecs`. Not imported by `Fixtures`. -/

namespace Fixtures.CodecUnsupported

/-- Not decidable: an unbounded `∃`. -/
@[leanto] structure Even where
  n : Nat
  even : ∃ k, n = 2 * k

@[leanto] def Even.half (e : Even) : Nat := e.n / 2

/-- A bound leanto cannot compute, inside another type. -/
@[leanto] structure Picks where
  len : Nat
  picks : List (Fin len)

@[leanto] def Picks.count (p : Picks) : Nat := p.picks.length

end Fixtures.CodecUnsupported
