import Leanto.Cli.Env
import Leanto.Eval
import Leanto.Cli.Scaffold

/-! `leanto eval`: running Lean expressions with JSON I/O and timeouts. -/
open Lean

namespace Leanto.Cli

/-! ## Running a Lean program (`leanto eval`): timeouts and honest deaths -/

/-- What a child Lean program did: the UInt32 Lean's `wait`/`tryWait`
returns for it, what it printed, and whether the timeout killed it.
Lean gives no separate signal report: a death by signal 9 and an honest
`exit 137` both come back as 137 (verified), so the code alone never
proves a signal. -/
structure ChildRun where
  exitCode : UInt32
  stdout : String
  stderr : String
  timedOut : Bool := false

/-- An exit code as words: `exit 3`. Never a signal claim: codes above
128 are reported as plain exits, because a program exiting 137 (or 200)
is indistinguishable, through Lean's `wait`, from one killed by a
signal. The one place a death is called a killing is the timeout path,
where `runWithTimeout` itself called `child.kill`. -/
def describeExit (code : UInt32) : String :=
  s!"exit {code}"

/-- The last `max` characters of `s` (a dead program may have printed a lot). -/
def tailStr (max : Nat) (s : String) : String :=
  if s.length ≤ max then s
  else "…" ++ (s.drop (s.length - max)).toString

/-- Run `cmd args` (through `sh -c`, `exec`ed so signals reach the program
itself, its output going to temp files so a full pipe cannot deadlock the
poll) for at most `timeoutSec` seconds (0: no limit), killing it when the
limit runs out. -/
def runWithTimeout (cmd : List String) (env : Array (String × Option String)) (timeoutSec : Nat) :
    IO ChildRun := do
  let (_, outFile) ← IO.FS.createTempFile
  let (_, errFile) ← IO.FS.createTempFile
  let script := "exec " ++ " ".intercalate (cmd.map Leanto.Cli.Scaffold.shQuote) ++
    s!" >{Leanto.Cli.Scaffold.shQuote outFile.toString} 2>{Leanto.Cli.Scaffold.shQuote errFile.toString}"
  let child ← IO.Process.spawn { cmd := "sh", args := #["-c", script], env := env }
  let mut code : Option UInt32 := none
  let mut timedOut := false
  let mut waited := 0  -- deciseconds, polled so no clock is needed
  while code.isNone do
    match ← child.tryWait with
    | some c => code := some c
    | none =>
      if timeoutSec > 0 && waited ≥ timeoutSec * 10 then
        timedOut := true
        child.kill
        code := some (← child.wait)
      else
        IO.sleep 100
        waited := waited + 1
  let stdout ← try IO.FS.readFile outFile catch _ => pure ""
  let stderr ← try IO.FS.readFile errFile catch _ => pure ""
  try IO.FS.removeFile outFile catch _ => pure ()
  try IO.FS.removeFile errFile catch _ => pure ()
  return { exitCode := code.getD 1, stdout, stderr, timedOut }

/-- Run the temp Lean program at `file` (`lean --run`) under the timeout. -/
def runLeanFile (file : System.FilePath) (sp : System.SearchPath) (sysroot : System.FilePath)
    (timeoutSec : Nat) : IO ChildRun :=
  runWithTimeout [(sysroot / "bin" / "lean").toString, "--run", file.toString]
    #[("LEAN_PATH", some (System.SearchPath.toString sp))] timeoutSec

/-- Whether `text` (a failed program's output) actually mentions a missing
instance, the only case where blaming `EncodeJson`/`DecodeJson` is
right. A program that died or hung usually says something else entirely. -/
def mentionsJson (text : String) : Bool :=
  text.contains "EncodeJson" || text.contains "DecodeJson"

/-! ## `leanto eval`: an expression's value, as JSON (Leanto/Eval.lean) -/

/-- The program `leanto eval` runs: `Leanto.Eval.applyN (<expr>) "<arg>"...`
elaborated in `mod`'s namespace, its result printed. (Through `lean --run`,
Lean's own front end: elaborating and evaluating in leanto's process needs
realizations of imported constants, which `importModules` does not set up.) -/
def evalProgram (mod : Name) (expr : String) (args : Array String) (derive : Array String) : String :=
  let call := s!"Leanto.Eval.apply{args.size} ({expr})" ++ String.join (args.toList.map (" " ++ ·.quote))
  s!"import {mod}\nimport Leanto.Eval\n\n" ++ String.join (derive.toList.map (· ++ "\n")) ++ s!"\nnamespace {mod}\ndef «leanto eval» : Except String String :=\n  {call}\nend {mod}\n\n" ++
  s!"def main : IO UInt32 := do\n  match {mod}.«leanto eval» with\n  | .ok json => IO.println (Leanto.Eval.mark ++ json); return 0\n  | .error e => IO.eprintln s!\"leanto eval: \{e}\"; return 1\n"

/-- What a type's fields, or a name for a type, mention: the project's own, not Lean's or leanto's. -/
def mentions (env : Environment) (t : Name) : List Name :=
  let used := match env.find? t with
    | some (.inductInfo iv) => iv.ctors.flatMap fun k => match env.find? k with | some i => i.type.getUsedConstants.toList | none => []
    -- (a name for a type: `abbrev Votes := List Vote`)
    | some (.defnInfo d) => if d.type.getForallBody.isSort then d.value.getUsedConstants.toList else []
    | _ => []
  used.filter fun c => !([`Init, `Std, `Lean, `Leanto, `Lake].contains (Leanto.Specs.moduleOf env c).getRoot)

/-- The inductive types among `start` and all that these mention, each after those that its fields mention. (An `.olean` keeps no
order of declaration.) -/
def typesOf (env : Environment) (start : List Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out := #[]
  -- (`true`: what it mentions is done)
  let mut todo := start.map (·, false)
  while let (c, done) :: rest := todo do
    todo := rest
    if done then
      if let some (.inductInfo _) := env.find? c then out := out.push c
    else if !seen.contains c then
      seen := seen.insert c
      todo := (mentions env c).map (·, false) ++ (c, true) :: rest
  return out

/-- What `leanto eval` needs of the types of `mod`'s functions, tagged or not: `EncodeJson` and `DecodeJson`, those of a field's type
first. A type without the tag may be one that Lean can derive neither for: that is an error only where a value needs it. -/
unsafe def evalDerivations (mod : Name) : IO (Array String) := do
  let env ← loadEnv mod
  let tagged := Leanto.exportedDecls env
  let inSignatures := tagged.toList.flatMap fun f => ((env.find? f).map (·.type.getUsedConstants.toList)).getD []
  let own := inSignatures.filter fun c => !([`Init, `Std, `Lean, `Leanto, `Lake].contains (Leanto.Specs.moduleOf env c).getRoot)
  let isType (n : Name) : Bool := match env.find? n with | some (.inductInfo _) => true | _ => false
  return (typesOf env (tagged.toList.filter isType ++ own)).flatMap fun t => #["EncodeJson", "DecodeJson"].filterMap fun cls =>
    if !tagged.contains t then some s!"leanto_derive Leanto.{cls} for {t}"
    -- (by the name that Lean gives an instance, derived or written as `instance : Leanto.<cls> T`)
    else if env.contains (t.getPrefix ++ Name.mkSimple s!"inst{cls}{t.getString!}") then none
    else some s!"deriving instance Leanto.{cls} for {t}"

/-- A panic's message without its backtrace, which is addresses. -/
def noBacktrace (text : String) : String :=
  "\n".intercalate <| (text.splitOn "\n").filter fun l =>
    l != "backtrace:" && (l.splitOn "(+0x").length == 1 && (l.splitOn ") [0x").length == 1

/-- The values in what an `eval` program printed; anything else that it said goes to stderr. None, if it panicked: Lean goes on with a
default value then, and only says so on stderr. (Having it abort instead, `LEAN_ABORT_ON_PANIC`, can take minutes where the system keeps
what a crashed program had in memory.) -/
def valuesOf (stdout stderr : String) (file name : String) : IO (Option (List String)) := do
  let (vs, rest) := (stdout.splitOn "\n").partition (·.startsWith Leanto.Eval.mark)
  let said := noBacktrace (("\n".intercalate rest ++ stderr).replace file name)
  unless said.trimAscii.isEmpty do IO.eprintln said.trimAscii.toString
  if ["PANIC at ", "Error: index out of bounds", "backtrace:"].any fun p => (stderr.splitOn p).length > 1 then
    IO.eprintln "leanto eval: the program panicked (above): an expression that does has no value"
    return none
  return some (vs.map fun v => (v.drop 1).toString)

/-- Split a `--timeout SECONDS` pair out of `leanto eval`'s file list (the
default `dflt`; 0 means no limit). `except`: why not. -/
def evalTimeout : List String → Nat → Except String (Nat × List String)
  | [], d => .ok (d, [])
  | "--timeout" :: s :: rest, _ => match s.toNat? with
    | some n => match evalTimeout rest n with
      | .ok (_, files) => .ok (n, files)
      | .error e => .error e
    | none => .error s!"leanto eval: --timeout {s}: not a number"
  | "--timeout" :: [], _ => .error "leanto eval: --timeout needs a number"
  | f :: rest, d => match evalTimeout rest d with
    | .ok r => .ok (r.1, f :: r.2)
    | .error e => .error e

/-- `leanto eval <Module> <expr> [<file.json>|-]... [--timeout SECONDS]` -/
unsafe def eval : List String → IO UInt32
  | mod :: expr :: files0 => do
    let (timeoutSec, files) ← match evalTimeout files0 120 with
      | .ok r => pure r
      | .error e => IO.eprintln e; return 2
    if files.length > Leanto.Eval.maxArgs then
      IO.eprintln s!"leanto eval: at most {Leanto.Eval.maxArgs} argument files"; return 2
    let mut args := #[]
    for f in files do
      try args := args.push (← if f == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile f)
      catch e => IO.eprintln s!"leanto eval: {f}: {e}"; return 2
    let derive ← evalDerivations mod.toName
    let (sysroot, sp) ← Leanto.Host.setup (← rootRef.get)
    let (h, file) ← IO.FS.createTempFile
    h.putStr (evalProgram mod.toName expr args derive)
    h.flush
    let out ← runLeanFile file sp sysroot timeoutSec
    try IO.FS.removeFile file catch _ => pure ()
    if out.exitCode == 0 && !out.timedOut then
      let some vs ← valuesOf out.stdout out.stderr file.toString "<expr>" | return 1
      for v in vs do IO.println v
      return 0
    -- Lean's messages name the temporary file: name the expression instead
    if out.exitCode == 1 && !out.timedOut && out.stderr.startsWith "leanto eval:" then
      IO.eprint ((out.stdout ++ out.stderr).replace file.toString "<expr>")
    else do
      let how := if out.timedOut then
          s!"timed out after {timeoutSec} second(s) and was killed ({describeExit out.exitCode})"
        else describeExit out.exitCode
      IO.eprintln s!"leanto eval: {expr}: the Lean program {how}"
      let shown := noBacktrace ((out.stdout ++ out.stderr).replace file.toString "<expr>")
      if mentionsJson shown then
        IO.eprintln "leanto eval: the program's output mentions JSON: the value needs \
          Leanto.EncodeJson, the arguments Leanto.DecodeJson"
      IO.eprint (tailStr 4000 shown)
    return 1
  | _ => do IO.eprintln usage; return 2


end Leanto.Cli
