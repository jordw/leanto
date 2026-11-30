import Billing

/-! Conformance vectors for the billing app: seeded simulations run by Lean
itself, written out with `Run.summary`. Every generated language must
reproduce each summary character for character. Run from apps/billing:
`lake env lean --run vectors/Vectors.lean > vectors/billing.json`. -/

open Lean Billing

def main : IO Unit := do
  let runs := (List.range 60).flatMap fun i =>
    let seed : UInt64 := UInt64.ofNat (i * 2654435761 + 11)
    [(seed, 10, 60), (seed, 25, 400)].map fun (seed, failPct, steps) =>
      Json.mkObj [("seed", .str (toString seed.toNat)), ("failPct", .str (toString failPct)),
                  ("steps", .str (toString steps)), ("summary", .str (simulate seed failPct steps).summary)]
  -- long runs: years of renewals, hundreds of invoices
  let long := [3, 4].map fun i =>
    let seed : UInt64 := UInt64.ofNat (i * 977 + 5)
    Json.mkObj [("seed", .str (toString seed.toNat)), ("failPct", .str "5"),
                ("steps", .str "4000"), ("summary", .str (simulate seed 5 4000).summary)]
  IO.println (Json.arr (runs ++ long).toArray).pretty
