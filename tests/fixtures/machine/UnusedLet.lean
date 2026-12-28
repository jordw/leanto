import Leanto
/-! A `let` that nothing reads, and one that only such a one reads (tests/genout/unused-let.sh). -/
namespace Fixtures.UnusedLet

@[leanto] def chain (n : Nat) : Nat := let a := n * 7; let _b := a + 1; n + 2
@[leanto] def kept (n : Nat) : Nat := let a := n * 7; let _b := a + 1; let c := a + 3; let _d := c * a; c + c
@[leanto] def loop (xs : List Nat) : Nat := Id.run do
  let mut s := 0
  for x in xs do
    let y := x * 2
    let _z := y + s
    s := s + x
  return s

end Fixtures.UnusedLet
