import Fixtures.Cases

/-! The reference timings for `bin/test --perf`: Lean's own cost of each
scaling benchmark (Fixtures/Perf.lean) at each size in tests/perf/benches.tsv.
Prints `bench<TAB>n<TAB>seconds per call`, as the runner in every language
does (tests/ts/perf.ts and its ports); tests/perf/compare.py compares how
the times grow. Run with `lake env lean --run` (interpreted: slower than
compiled Lean by a constant factor, with the same in-place updates). -/

open Fixtures.Cases

/-- Seconds per call of `perf.<w>` at `n`: calls repeated for at least
20 ms. The argument depends on the call count, so no call is shared. -/
def sample (w : String) (n : Nat) : IO Float := do
  let start ← IO.monoNanosNow
  let mut k := 0
  let mut now := start
  let mut sink := 0
  while k == 0 || now - start < 20000000 do
    let r := run s!"perf.{w}" (toString n ++ (if k > 1000000000 then "x" else ""))
    sink := sink + r.length
    k := k + 1
    now ← IO.monoNanosNow
  if sink == 0 then IO.eprintln s!"{w}: empty result"
  return (now - start).toFloat / 1e9 / k.toFloat

def median3 (w : String) (n : Nat) : IO Float := do
  let a ← sample w n
  let b ← sample w n
  let c ← sample w n
  return max (min a b) (min (max a b) c)

def main (args : List String) : IO Unit := do
  let path := args.headD "tests/perf/benches.tsv"
  for line in ← IO.FS.lines path do
    if line.startsWith "#" || line.trimAscii.isEmpty then continue
    let fields := line.splitOn "\t"
    let w := fields.headD ""
    let sizes := ((fields.getD 1 "").splitOn " ").filterMap String.toNat?
    -- warm up for 0.3 s at the smallest size
    let t0 ← IO.monoNanosNow
    while (← IO.monoNanosNow) - t0 < 300000000 do
      discard <| sample w (sizes.headD 1)
    for n in sizes do
      let t ← median3 w n
      IO.println s!"{w}\t{n}\t{t}"
      (← IO.getStdout).flush
      if t > 2.0 then break
