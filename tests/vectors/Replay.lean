import Fixtures.Replay.All

/-! Lean's own results for every replayed suite (`Fixtures.Replay`,
`Fixtures.Replay.All`): `{suite, case, result}`, one per line, in each
suite's order. Each language's runner (tests/<lang>/replay*) runs the
generated suites and compares its strings with these. A case's name must be
unique in its suite. -/

open Lean Fixtures.Replay

def main : IO Unit := do
  let mut lines : Array String := #[]
  for s in suites do
    let mut seen : Std.HashSet String := {}
    for c in s.cases do
      if seen.contains c.name then
        throw (IO.userError s!"suite {s.name}: two cases named {c.name}")
      seen := seen.insert c.name
      lines := lines.push (Json.mkObj [("suite", .str s.name), ("case", .str c.name),
        ("result", .str (c.run ()))]).compress
  IO.println ("[\n" ++ ",\n".intercalate lines.toList ++ "\n]")
