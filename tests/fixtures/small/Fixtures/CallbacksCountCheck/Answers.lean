import tests.fixtures.small.Fixtures.Callbacks
/-! How many times Lean calls a callback (tests/fixtures/small/Fixtures/host-run.sh): each host passes functions that
count their calls, runs the generated functions and prints the same lines. The generated code must call the
host exactly as often as Lean does, so every count below is Lean's own, counted by a function with a side
effect that is only there to count (`counted`); the host functions are those of CallbacksCheck. -/
open Small.Fixtures.Callbacks

unsafe def countedUnsafe {α β : Type} (r : IO.Ref Nat) (f : α → β) (x : α) : β :=
  unsafeBaseIO (do r.modify (· + 1); pure (f x))

/-- `f`, counting its calls in `r`; to Lean's compiler an ordinary function. -/
@[implemented_by countedUnsafe] def counted {α β : Type} (_ : IO.Ref Nat) (f : α → β) (x : α) : β := f x

def f (x : Nat) : Nat := 3 * x + 1
def g (a b : Nat) : Nat := 10 * a + b
def even (x : Nat) : Bool := x % 2 == 0
def name (n : Nat) : String := "n" ++ toString n
def neg (x : Int) : Int := 7 - x

/-- Prints what was computed (which forces it), then how many times the callback ran, and starts the count again. -/
def report (r : IO.Ref Nat) (what : String) (value : String) : IO Unit := do
  IO.println s!"{what} {value} calls {← r.get}"
  r.set 0

def main : IO Unit := do
  let r ← IO.mkRef 0
  report r "twice" (toString (twice (counted r f) 5))
  report r "combine" (toString (combine (fun a b => counted r (fun p : Nat × Nat => g p.1 p.2) (a, b)) 2 3))
  report r "pick" (toString (pick (counted r even) 4 7) ++ toString (pick (counted r even) 5 7))
  report r "label" (label (counted r name) 12)
  report r "sumMapped" (toString (sumMapped (counted r f) [1, 2, 3, 4]))
  report r "iterate" (toString (iterate (counted r f) 4 1))
  report r "shift" (shift (counted r neg) "v=" 10)
  report r "shift negative" (shift (counted r neg) "v=" 30)
