import tests.fixtures.small.Fixtures.CallbacksDecide
/-! Lean's answers for the callbacks inside of `decide`, and how often Lean calls them (tests/fixtures/small/Fixtures/host-run.sh). -/
open Small.Fixtures.CallbacksDecide

unsafe def countedUnsafe {α β : Type} (r : IO.Ref Nat) (f : α → β) (x : α) : β :=
  unsafeBaseIO (do r.modify (· + 1); pure (f x))

/-- `f`, counting its calls in `r`; to Lean's compiler an ordinary function. -/
@[implemented_by countedUnsafe] def counted {α β : Type} (_ : IO.Ref Nat) (f : α → β) (x : α) : β := f x

def score (x : Nat) : Nat := 3 * x + 1
def name (n : Nat) : String := "n" ++ toString n

/-- Prints what was computed (which forces it), then how many times the callback ran, and starts the count again. -/
def report (r : IO.Ref Nat) (what : String) (value : String) : IO Unit := do
  IO.println s!"{what} {value} calls {← r.get}"
  r.set 0

def main : IO Unit := do
  let r ← IO.mkRef 0
  report r "atLeast" (toString (atLeast (counted r score) 10 3))
  report r "atLeast not" (toString (atLeast (counted r score) 11 3))
  report r "within" (toString (within (counted r score) 4 9 1 3))
  report r "within not" (toString (within (counted r score) 5 9 1 3))
  report r "same" (toString (same (counted r name) 12 "n12"))
  report r "same not" (toString (same (counted r name) 12 "n1"))
  report r "count" (toString (count (counted r score) 5 [1, 2, 3, 4]))
