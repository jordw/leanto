import Leanto
/-! Helpers for the audit probes: each probe module writes its cases, with
Lean's own results, to `expected/<Module>.jsonl` (one JSON object per line:
`{"f": name, "args": [json...], "r": json}`), read by audit/ts/*.test.ts. -/
namespace Probe
open Leanto
deriving instance Leanto.EncodeJson for Ordering

def case {α} [EncodeJson α] (f : String) (args : List String) (r : α) : String :=
  s!"\{\"f\":{EncodeJson.str f},\"args\":[{",".intercalate args}],\"r\":{encodeJson r}}"

def j {α} [EncodeJson α] (a : α) : String := encodeJson a

def emit (file : String) (cases : List String) : IO Unit := do
  IO.FS.createDirAll "expected"
  IO.FS.writeFile s!"expected/{file}.jsonl" ("\n".intercalate cases ++ "\n")
end Probe
