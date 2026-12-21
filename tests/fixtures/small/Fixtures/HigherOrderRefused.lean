import Leanto
/-! Recursion where the function argument changes at every call: there is no
finite specialisation, so this is refused (see `HigherOrder` for the
same-function recursion that does translate). Not in fixtures.sh's gen list
for the good case; the fixtures lane checks that gen refuses it. -/
namespace Small.Fixtures.HigherOrderRefused

/-- Each recursive call wraps the function in a new one, so specialising
`shift` to `inc` would need a fresh copy for `fun x => inc x + 1`, then for
`fun x => inc x + 1 + 1`, and so on. -/
def shift (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => shift (fun x => f x + 1) n

def inc (x : Nat) : Nat := x + 1

@[leanto] def go (n : Nat) : Nat := shift inc n

end Small.Fixtures.HigherOrderRefused
