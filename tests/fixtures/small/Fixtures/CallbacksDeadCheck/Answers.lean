import tests.fixtures.small.Fixtures.CallbacksDead
/-! Lean's own host-call logs for the dead-code checks (host-run.sh): f x = 3 x + 1, p = even; each line is the
result and the calls the host saw, in order, as recorded by functions with a side effect that is only there to record. -/
open Small.Fixtures.CallbacksDead

abbrev Log := IO.Ref (Array String)

unsafe def fU (r : Log) (x : Nat) : Nat := unsafeBaseIO (do r.modify (·.push s!"f {x}"); pure (3 * x + 1))
@[implemented_by fU] def fR (_ : Log) (x : Nat) : Nat := 3 * x + 1
unsafe def pU (r : Log) (x : Nat) : Bool := unsafeBaseIO (do r.modify (·.push s!"p {x}"); pure (x % 2 == 0))
@[implemented_by pU] def pR (_ : Log) (x : Nat) : Bool := x % 2 == 0

def report (r : Log) (what value : String) : IO Unit := do
  IO.println s!"{what} {value} | {String.intercalate "; " (← r.get).toList}"
  r.set #[]

def main : IO Unit := do
  let r : Log ← IO.mkRef #[]
  let f := fR r
  let p := pR r
  report r "unusedLet small" (toString (unusedLet f 4))
  report r "unusedLet large" (toString (unusedLet f 8))
  report r "oneBranch even" (toString (oneBranch p f 2))
  report r "oneBranch odd" (toString (oneBranch p f 3))
