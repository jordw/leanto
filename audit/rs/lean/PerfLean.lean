import Probe.Perf
def main (args : List String) : IO Unit := do
  let n := args.head!.toNat!
  for (name, f) in [("setBangLoop", Probe.Perf.setBangLoop), ("setBangRecSum", Probe.Perf.setBangRecSum)] do
    let t0 ← IO.monoNanosNow
    let r1 := f n
    IO.print s!"{name} n={n} -> {r1}"
    let t1 ← IO.monoNanosNow
    let r2 := f (2 * n)
    let t2 ← IO.monoNanosNow
    IO.println s!" 2n -> {r2}  {(t1 - t0) / 1000000}ms  2n {(t2 - t1) / 1000000}ms"
