import tests.fixtures.small.Fixtures.Callbacks
/-! Lean's own answers for the callback host checks (tests/fixtures/small/Fixtures/host-run.sh). Each host passes the
same concrete functions, calls the generated functions and prints the same lines:
 f x = 3 x + 1, g a b = 10 a + b, even, name n = "n" ++ n, neg x = 7 - x (on Int). -/
open Small.Fixtures.Callbacks

def f (x : Nat) : Nat := 3 * x + 1
def g (a b : Nat) : Nat := 10 * a + b
def even (x : Nat) : Bool := x % 2 == 0
def name (n : Nat) : String := "n" ++ toString n
def neg (x : Int) : Int := 7 - x

def main : IO Unit := do
  IO.println s!"twice {twice f 5}"
  IO.println s!"combine {combine g 2 3}"
  IO.println s!"pick {pick even 4 7} {pick even 5 7}"
  IO.println s!"label {label name 12}"
  IO.println s!"sumMapped {sumMapped f [1, 2, 3, 4]}"
  IO.println s!"iterate {iterate f 4 1}"
  IO.println s!"shift {shift neg "v=" 10} {shift neg "v=" 3}"
