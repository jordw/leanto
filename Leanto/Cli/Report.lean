import Lean

/-!
# What went wrong, as JSON (`leanto models check --json`, `leanto machines check --json`)

A command says what it finds in words, for people, wherever it finds it. With `--json` those words are caught, and one JSON object is
printed in their place: its `ok` and `exit` are the command's own, `problems` has what the command, or a leanto that it ran, recorded
(`problem`) and every Lean or gen message with a place, and `output` has the words, if it failed.
-/
namespace Leanto.Cli.Report
open Lean

/-- The file that problems are added to, one JSON object on a line: this process's, or that of the leanto that ran it. -/
initialize file : IO.Ref (Option System.FilePath) ← IO.mkRef none

def reportVar : String := "LEANTO_REPORT"

def path : IO (Option System.FilePath) := do
  if let some f ← file.get then return some f
  return (← IO.getEnv reportVar).map System.FilePath.mk

/-- Records a problem, if someone asked. -/
def problem (kind : String) (fields : List (String × Json)) : IO Unit := do
  let some f ← path | return
  let h ← IO.FS.Handle.mk f .append
  h.putStrLn (Json.mkObj (("kind", .str kind) :: fields)).compress

/-- For a leanto that this one runs. -/
def childEnv : IO (Array (String × Option String)) := do
  return ((← path).map fun f => #[(reportVar, some f.toString)]).getD #[]

/-- `File.lean:3:7: rest`, and what is before it is `pre`. -/
def placed (l : String) : Option (String × Nat × Nat × String) :=
  match l.splitOn ".lean:" with
  | f :: rest@(_ :: _) => match (".lean:".intercalate rest).splitOn ":" with
    | a :: b :: c :: more => match a.toNat?, b.toNat? with
      | some a, some b => some (f ++ ".lean", a, b, (":".intercalate (c :: more)).trimAscii.toString)
      | _, _ => none
    | _ => none
  | _ => none

/-- A message's level, place and text: Lake's `error: F.lean:1:2: …`, or gen's `F.lean:1:2: error: …`. -/
def message (l : String) : Option (String × String × Nat × Nat × String) := do
  for level in ["error", "warning"] do
    if l.startsWith (level ++ ": ") then
      let (f, a, b, m) ← placed (l.drop (level.length + 2)).toString
      return (level, f, a, b, m)
    if let some (f, a, b, m) := placed l then
      if m.startsWith (level ++ ": ") then return (level, f, a, b, (m.drop (level.length + 2)).toString)
  none

/-- The messages with a place in a command's output, each with the lines that belong to it. -/
def messages (text : String) : List Json := Id.run do
  let mut out : List (List (String × Json) × String) := []
  let mut on := false
  for l in text.splitOn "\n" do
    if let some (level, f, a, b, m) := message l then
      out := ([("kind", .str "message"), ("level", .str level), ("file", .str f), ("line", toJson a), ("column", toJson b)], m) :: out
      on := true
    else if ["error: ", "warning: ", "info: ", "leanto", "model ", "Some required", "- ", "✖", "⚠", "ℹ", "✔"].any (l.startsWith ·) then on := false
    else if on && !l.trimAscii.isEmpty then
      if let (fs, m) :: r := out then out := (fs, m ++ "\n" ++ l) :: r
  return (out.reverse.map fun (fs, m) => Json.mkObj (fs ++ [("text", .str m)])).eraseDups

/-- Runs `x`, and prints what it found as one JSON object: with `fields`' too, which are asked when it is done. -/
def asJson (x : IO UInt32) (fields : IO (List (String × Json))) : IO UInt32 := do
  let (h, f) ← IO.FS.createTempFile
  h.flush
  file.set (some f)
  let (text, code) ← IO.FS.withIsolatedStreams (isolateStderr := true) do
    try x catch e => IO.eprintln s!"error: {e}"; return 1
  let recorded := (← IO.FS.lines f).toList.filterMap fun l => (Json.parse l).toOption
  file.set none
  try IO.FS.removeFile f catch _ => pure ()
  IO.println (Json.mkObj ([("ok", toJson (code == 0)), ("exit", toJson code.toNat)] ++ (← fields) ++
    [("problems", .arr (recorded ++ messages text).toArray)] ++ (if code == 0 then [] else [("output", .str text)]))).compress
  return code

/-! ## Build output -/

/-- Lake's output without the commands that it ran, and its progress lines, which say nothing to who reads why a build failed:
`LEANTO_VERBOSE=1` keeps them. -/
def quiet (text : String) : IO String := do
  if (← IO.getEnv "LEANTO_VERBOSE").any (· != "0") then return text
  return "\n".intercalate ((text.splitOn "\n").filter fun l => !(l.startsWith "trace: .> ") && (l.splitOn "Running job computation").length == 1)

end Leanto.Cli.Report
