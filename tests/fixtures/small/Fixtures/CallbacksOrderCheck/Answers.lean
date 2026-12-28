import tests.fixtures.small.Fixtures.CallbacksOrder
/-! Lean's own host-call logs for the order checks (host-run.sh). Each host passes recording functions
(f x = 3 x + 1, h a b = 10 a + b, p = even), runs the same calls and prints, for each, the result and the
calls the host saw in order. The logs here are Lean's, recorded by functions with a side effect that is only
there to record. -/
open Small.Fixtures.CallbacksOrder

abbrev Log := IO.Ref (Array String)

unsafe def fU (r : Log) (x : Nat) : Nat := unsafeBaseIO (do r.modify (·.push s!"f {x}"); pure (3 * x + 1))
@[implemented_by fU] def fR (_ : Log) (x : Nat) : Nat := 3 * x + 1
unsafe def hU (r : Log) (p : Nat × Nat) : Nat := unsafeBaseIO (do r.modify (·.push s!"h {p.1} {p.2}"); pure (10 * p.1 + p.2))
@[implemented_by hU] def hR (_ : Log) (p : Nat × Nat) : Nat := 10 * p.1 + p.2
unsafe def pU (r : Log) (x : Nat) : Bool := unsafeBaseIO (do r.modify (·.push s!"p {x}"); pure (x % 2 == 0))
@[implemented_by pU] def pR (_ : Log) (x : Nat) : Bool := x % 2 == 0

def report (r : Log) (what value : String) : IO Unit := do
  IO.println s!"{what} {value} | {String.intercalate "; " (← r.get).toList}"
  r.set #[]

def main : IO Unit := do
  let r : Log ← IO.mkRef #[]
  let f := fR r
  let h := fun a b => hR r (a, b)
  let p := pR r
  report r "argOrder" (toString (argOrder f h 1 2))
  report r "sumOrder" (toString (sumOrder f 1 2))
  report r "andOrder 0 1" (toString (andOrder p 0 1))
  report r "andOrder 1 0" (toString (andOrder p 1 0))
  report r "orOrder 0 1" (toString (orOrder p 0 1))
  report r "orOrder 1 0" (toString (orOrder p 1 0))
  report r "ifOrder 2" (toString (ifOrder p f 2))
  report r "ifOrder 3" (toString (ifOrder p f 3))
  report r "condOrder 2 4" (toString (condOrder p f 2 4))
  report r "condOrder 2 3" (toString (condOrder p f 2 3))
  report r "condOrder 1 4" (toString (condOrder p f 1 4))
  report r "matchOrder succ" (toString (matchOrder f 5))
  report r "matchOrder zero" (toString (matchOrder f 0))
  report r "letOrder" (toString (letOrder f 1 2))
  report r "nested" (toString (nested f h 1 2))
  report r "mapSum" (toString (mapSum f [1, 2, 3]))
  report r "foldrOrder" (toString (foldrOrder h [1, 2, 3]))
  report r "foldTwice" (toString (foldTwice h [1, 2, 3]))
  report r "foldFirsts" (toString (foldFirsts f [1, 2, 3]))
  report r "filterCount" (toString (filterCount p [1, 2, 3, 4]))
  report r "recList" (toString (recList f [1, 2, 3]))
  report r "spec" (toString (spec f 1))
  report r "viaBranch even" (toString (viaBranch p f 2))
  report r "viaBranch odd" (toString (viaBranch p f 3))
