import Leanto
/-! String positions with no `Nat` or `Int` named anywhere: the positions'
offsets are the runtime's `Nat`, which only its position functions give and
take, so the generated Rust crate must still turn on `Nat` (it once was
generated without it and did not build). bin/test generates and builds it on
its own, like Fixtures/PlainNumbers.lean. -/

namespace Fixtures.PlainStrPos
/-- The last character, `' '` for the empty string. -/
@[leanto] def lastChar (s : String) : Char :=
  if h : s.endPos = s.startPos then ' ' else (s.endPos.prev h).get (by simp)
@[leanto] def sameSize (s t : String) : Bool := s.utf8ByteSize == t.utf8ByteSize
end Fixtures.PlainStrPos
