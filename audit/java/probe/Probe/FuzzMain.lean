import Probe.Fuzz
open Probe.Fuzz

/-- Lean's side of the differential fuzz: `fuzz <n>` prints every result. -/
def main (args : List String) : IO Unit := do
  let n := (args.headD "2000").toNat!
  for l in strAll n ++ intAll n ++ natAll n ++ uintAll n do IO.println l
