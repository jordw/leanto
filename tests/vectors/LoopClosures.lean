import Fixtures.Cases

/-! Closures built in loops, 300,000 iterations (audit/rs R5): Rust runs
these as loops (`Leanto.IR.tailLoops`); the other languages keep them
recursive, so only tests/rs/tests/loop_closures.rs replays them. -/

open Lean

def main : IO Unit := do
  let cases := ["index", "local", "acc"].map fun w =>
    Json.mkObj [("which", .str s!"loopfn.{w}"), ("arg", .str "300000"),
      ("result", .str (Fixtures.Cases.run s!"loopfn.{w}" "300000"))]
  IO.println (Json.arr cases.toArray).pretty
