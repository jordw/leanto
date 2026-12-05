import Probe.Bench
open Probe.Bench

/-- Times `f a`: `a` comes from the command line so that nothing is computed at compile time. -/
def time {α} (what : String) (a : α) (f : α → String) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let r := f a
  IO.println s!"{what} = {r}: {((← IO.monoNanosNow) - t0) / 1000000} ms"

def main (args : List String) : IO Unit := do
  let n := (args.headD "1000000").toNat!
  for _ in [0:3] do
    time s!"collatz {n}" n fun n => toString (collatz n)
    time s!"collatz64 {n}" n fun n => toString (collatz64 n)
    let m := n / 5
    let s := String.ofList ((List.range m).map fun i => if i % 3 == 0 then '7' else if i % 3 == 1 then 'é' else '€')
    time s!"digits ({m} chars)" s fun s => toString (digits s)
    let xs := (List.range m).toArray
    time s!"sumIdx ({m})" xs fun xs => toString (sumIdx xs)
    time s!"sumRec ({m})" xs.toList fun xs => toString (sumRec xs)
