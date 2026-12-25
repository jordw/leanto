import Leanto
/-! One function that every language can have, and one that none can (tests/genout/messages.sh). -/
namespace Fixtures.RefusedOne

@[leanto] def twice (n : Nat) : Nat := n + n

@[leanto] def total (xs : List Nat) : Nat := Id.run do
  let mut t := 0
  for _h : x in xs do t := t + x
  return t

end Fixtures.RefusedOne
