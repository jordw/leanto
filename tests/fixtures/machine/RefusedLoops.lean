import Leanto
/-! Loops that leanto doesn't have, each refused with what to write (tests/genout/loops.sh). -/
namespace Fixtures.RefusedLoops

@[leanto] def isWhile (n : Nat) : Nat := Id.run do
  let mut i := 0
  while i < n do i := i + 2
  return i
@[leanto] def besideRange (xs : List Nat) : Nat := Id.run do
  let mut t := 0
  for x in xs, i in 3...9 do t := t + x * i
  return t

end Fixtures.RefusedLoops
