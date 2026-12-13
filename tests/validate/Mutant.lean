import Leanto.Cli
import Leanto.Validate
import Fixtures.Validate

/-!
# A wrong transcription is not proved (tests/validate/run.sh)

`Fixtures.Validate.gap` is `a - b`. Its printed transcription is taken from
the printer, and then a wrong one is made by replacing its `-` with `+`: the
mistake a wrong primitive mapping would make. The label of the right
transcription must be proved, and the label of the wrong one must be tested
only: a proof of a false equation does not exist, so the automation cannot
close it. Prints one line per check; the script compares them.
-/

open Lean

unsafe def main : IO UInt32 := do
  enableInitializersExecution
  Leanto.Cli.validateRef.set true
  let mod := `Fixtures.Validate
  let some mods ← Leanto.Cli.lowerModule mod (plain := true) | return 1
  let env ← Leanto.Cli.loadEnv mod
  let tagged := Leanto.exportedDecls env
  let fns := mods.foldl (init := #[]) fun acc m => acc ++ m.fns.filter (tagged.contains ·.name)
  let (parts, _) ← (Leanto.Transcribe.transcribeParts fns).toIO
    { fileName := "<validate-test>", fileMap := default } { env }
  let gap := `Fixtures.Validate.gap
  -- the printed text of `gap`, with its `-` written as `+`
  let mutate : Except String String → Except String String
    | .ok t => .ok (t.replace " - " " + ")
    | .error e => .error e
  let wrong := parts.map fun (f, r) => if f.name == gap then (f, mutate r) else (f, r)
  let text : Except String String → String
    | .ok t => t
    | .error e => e
  let printedText (ps : Array (Leanto.IR.FnDecl × Except String String)) : String :=
    ps.foldl (fun acc (f, r) => if f.name == gap then text r else acc) ""
  let changed := printedText wrong != printedText parts
  IO.println s!"mutant: {if changed then "made" else "NOT MADE"}"
  for (label, ps) in [("right", parts), ("wrong", wrong)] do
    for v in ← Leanto.Validate.verdictsOf env fns ps do
      if v.fn == gap then IO.println s!"{label} {v.fn} {v.label}"
  return 0
