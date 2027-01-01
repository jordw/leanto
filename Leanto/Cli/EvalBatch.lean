import Leanto.Cli.Main
import Leanto.Cli.ModelsCmd

/-!
# `leanto eval <Module> --batch`: many values from one run of Lean

A line of input is `{"expr": "…", "args": […]}`, or the expression alone as a JSON string; a line of output is that value, as `eval`
prints it. An expression that comes again with other arguments is elaborated once. There is a value for every line, or none at all: a
host's test never reads a file that is half there.
-/
namespace Leanto.Cli.EvalBatch
open Lean

def usage : String :=
  "usage: leanto eval <Module> --batch [<file.jsonl>|-] [--timeout SECONDS]\n" ++
  "  a line of input: {\"expr\": \"total\", \"args\": [[\"1\", \"2\"]]}, or an expression alone as a JSON string\n" ++
  "  a line of output: the value, as JSON. If a line has none, the error names it, nothing is on stdout, and the exit code is 1"

/-- A line of input: its number, the expression, and its arguments as JSON text. -/
structure Call where
  line : Nat
  expr : String
  args : List String

def call (n : Nat) (l : String) : Except String Call := do
  let j ← (Json.parse l).mapError (s!"line {n}: not JSON: {·}")
  match j with
  | .str e => return ⟨n, e, []⟩
  | .obj _ =>
    let .ok (.str e) := j.getObjVal? "expr" | throw s!"line {n}: want \"expr\": an expression, as a string"
    let args ← match j.getObjVal? "args" with
      | .ok (.arr xs) => pure (xs.toList.map (·.compress))
      | .ok _ => throw s!"line {n}: \"args\" is an array, of an argument each"
      | .error _ => pure []
    if args.length > Leanto.Eval.maxArgs then throw s!"line {n}: at most {Leanto.Eval.maxArgs} arguments"
    let extra := (j.getObj?.toOption.map fun o => (o.toList.map (·.1)).filter fun k => k != "expr" && k != "args").getD []
    unless extra.isEmpty do throw s!"line {n}: unknown key {", ".intercalate extra} (want expr and args)"
    return ⟨n, e, args⟩
  | _ => throw s!"line {n}: want an object with \"expr\", or a string"

/-- The program: a function for each expression with a number of arguments, and at which line of the program each starts. -/
def program (mod : Name) (derive : Array String) (fns : List (String × Nat)) : String × List Nat := Id.run do
  let mut text := s!"import {mod}\nimport Leanto.Eval\n\n" ++ String.join (derive.toList.map (· ++ "\n")) ++ s!"\nnamespace {mod}\n"
  let mut starts := []
  for (e, n) in fns, i in [0:fns.length] do
    starts := starts ++ [(text.splitOn "\n").length]
    text := text ++ s!"def «leanto eval {i}» (_args : Array String) : Except String String :=\n  Leanto.Eval.apply{n} ({e})" ++
      String.join ((List.range n).map fun k => s!" (_args.getD {k} \"\")") ++ "\n"
  text := text ++ s!"end {mod}\n\ndef main (args : List String) : IO UInt32 :=\n  Leanto.Eval.batch #[" ++
    ", ".intercalate ((List.range fns.length).map fun i => s!"{mod}.«leanto eval {i}»") ++ "] (args.headD \"\")\n"
  return (text, starts)

/-- Lean's messages about the program, with the input's line and expression in place of the program's place. -/
def explain (text file : String) (starts : List Nat) (lineOf : List (Nat × String)) : String :=
  "\n".intercalate <| (text.splitOn "\n").map fun l =>
    if !l.startsWith (file ++ ":") then l else
      match ((l.drop (file.length + 1)).toString.splitOn ":") with
      | a :: _ :: rest => match a.toNat? with
        | some a => match (starts.zip lineOf).reverse.find? (·.1 ≤ a) with
          | some (_, n, e) => s!"line {n}: {e}:{":".intercalate rest}"
          | none => l
        | none => l
      | _ => l

unsafe def run (mod : Name) (args : List String) : IO UInt32 := do
  let (timeoutSec, files) ← match Leanto.Cli.evalTimeout (args.filter (· != "--batch")) 120 with
    | .ok r => pure r
    | .error e => IO.eprintln e; return 2
  let text ← match files with
    | [] | ["-"] => (← IO.getStdin).readToEnd
    | [f] => try IO.FS.readFile f catch e => IO.eprintln s!"leanto eval: {f}: {e}"; return 2
    | _ => IO.eprintln usage; return 2
  let mut read := []
  let mut bad := false
  let lines := (text.trimAsciiEnd.toString.splitOn "\n")
  for l in lines, i in [1:lines.length + 1] do
    -- (a value is on the line that its expression is on)
    if l.trimAscii.isEmpty then
      if lines.length > 1 then IO.eprintln s!"leanto eval: line {i} is empty"; bad := true
      continue
    match call i l with
    | .ok c => read := c :: read
    | .error e => IO.eprintln s!"leanto eval: {e}"; bad := true
  if bad then return 2
  let calls := read.reverse
  if calls.isEmpty then IO.eprintln "leanto eval: no line to evaluate"; return 2
  let mut index : Std.HashMap (String × Nat) Nat := {}
  let mut fns : Array (String × Nat) := #[]
  let mut lineOf : Array (Nat × String) := #[]
  let mut data := ""
  for c in calls do
    let k := (c.expr, c.args.length)
    unless index.contains k do
      index := index.insert k fns.size; fns := fns.push k; lineOf := lineOf.push (c.line, c.expr)
    -- (JSON text has no tab and no line end in it)
    data := data ++ "\t".intercalate (toString c.line :: toString (index.getD k 0) :: c.args) ++ "\n"
  let derive ← Leanto.Cli.evalDerivations mod
  let (sysroot, sp) ← Leanto.Host.setup (← Leanto.Cli.rootRef.get)
  let (prog, starts) := program mod derive fns.toList
  let (h, file) ← IO.FS.createTempFile
  h.putStr prog; h.flush
  let (h, input) ← IO.FS.createTempFile
  h.putStr data; h.flush
  let out ← Leanto.Cli.runWithTimeout [(sysroot / "bin" / "lean").toString, "--run", file.toString, input.toString]
    #[("LEAN_PATH", some (System.SearchPath.toString sp))] timeoutSec
  for f in [file, input] do try IO.FS.removeFile f catch _ => pure ()
  if out.exitCode == 0 && !out.timedOut then
    let some vs ← Leanto.Cli.valuesOf (explain out.stdout file.toString starts lineOf.toList) out.stderr file.toString "<batch>" | return 1
    unless vs.length == calls.length do
      IO.eprintln s!"leanto eval: {vs.length} values for {calls.length} lines, which is a bug in leanto"; return 1
    for v in vs do IO.println v
    return 0
  if out.timedOut then
    IO.eprintln s!"leanto eval: timed out after {timeoutSec} second(s) and was killed (--timeout SECONDS)"; return 1
  -- (a failure in the run is on stderr, and what Lean says of the program on stdout)
  let shown := Leanto.Cli.noBacktrace <| explain (if out.stderr.startsWith "line " then out.stderr else out.stdout ++ out.stderr) file.toString starts lineOf.toList
  IO.eprintln s!"leanto eval: no value for every line ({Leanto.Cli.describeExit out.exitCode}):"
  if Leanto.Cli.mentionsJson shown then
    IO.eprintln "leanto eval: the output mentions JSON: a value needs Leanto.EncodeJson, an argument Leanto.DecodeJson"
  IO.eprint (if shown.length ≤ 8000 then shown else (shown.take 8000).toString ++ "…\n")
  return 1

unsafe def main (args : List String) : IO UInt32 := do
  -- `--model M`, first or after a module's name, is `M.Api` instead: a host's command names the module of its first model
  let args ← match args with
    | "--model" :: m :: rest | _ :: "--model" :: m :: rest =>
      unless rest.isEmpty || (← (((← Leanto.Cli.rootRef.get).getD ".") / m / "Api.lean").pathExists) do
        IO.eprintln s!"leanto eval: no model {m} here (a folder {m}/ with an Api.lean)"; return 2
      pure ((m ++ ".Api") :: rest)
    | mod :: _ =>
      -- (a host's command names the model that it was made with, which can be gone)
      let root := (← Leanto.Cli.rootRef.get).getD "."
      let first := (mod.dropEnd 4).toString
      -- (what Lake built of a model that is gone stays in the project's own folder)
      let own ← try IO.FS.realPath (root / ".lake" / "build" / "lib" / "lean") catch _ => pure root
      let built := do
        for p in System.SearchPath.parse ((← IO.getEnv "LEAN_PATH").getD "") do
          if ← (System.mkFilePath (p.toString :: first.splitOn ".") / "Api.olean").pathExists then
            if (← try IO.FS.realPath p catch _ => pure p) != own || (← ModelsCmd.hasSource root mod) then return true
        return false
      if (← IO.getEnv "LEANTO_MODEL").isSome || !mod.endsWith ".Api" || mod.startsWith "-" || (← (System.mkFilePath (root.toString :: (first.splitOn "."))  / "Api.lean").pathExists) || (← built) then pure args else
      match ← ModelsCmd.discover root with
      | [] => pure args
      | ms => IO.eprintln s!"leanto eval: there is no model {first} here: say which one with --model ({", ".intercalate (ms.map (·.name))})"; return 2
    | args => pure args
  match args with
  | mod :: rest =>
    if !rest.contains "--batch" then Leanto.Cli.eval args
    else if rest.contains "--help" || mod.startsWith "-" then IO.eprintln usage; return 2
    else run mod.toName rest
  | _ => Leanto.Cli.eval args

end Leanto.Cli.EvalBatch
