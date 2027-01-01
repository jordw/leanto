import Leanto.Cli.Gen.Files

/-! `leanto gen --compile`: the language's own compiler reads the files, with those of the models that they use, before any is written. The
proofs are about what the code computes, in the language as leanto reads it; that a compiler takes it is not among what they say. -/
namespace Leanto.Cli.Gen
open Lean System

/-- The program `cmd`: of the host's project (`node_modules/.bin`, `.venv/bin` in `out` or a directory above it), or on PATH. -/
partial def tool? (out : FilePath) (cmd : String) : IO (Option String) := do
  let rec up (d : FilePath) : IO (Option String) := do
    for sub in ["node_modules/.bin", ".venv/bin"] do
      if ← (d / sub / cmd).pathExists then return some (d / sub / cmd).toString
    match d.parent with | some p => if p == d then return none else up p | none => return none
  let here ← IO.currentDir
  let start := if out.isAbsolute then out else here / out
  if let some t ← up start then return some t
  for d in System.SearchPath.parse ((← IO.getEnv "PATH").getD "") do
    if !d.toString.isEmpty && (← (d / cmd).pathExists) then return some cmd
  return none

/-- Runs the compiler of each target. `results`: the module's own files, by target. -/
def compileFiles (targets : List (Target × FilePath)) (o : Opts) (mod : Name) (results : List Files) : Step Unit := do
  for (((t, out), files), i) in (targets.zip results).zipIdx do
    let theirs := (closure o.cross).flatMap fun b => ((b.results[i]?).map (·.files)).getD []
    let all := theirs.foldl (fun fs f => if fs.any (·.1 == f.1) then fs else fs ++ [f]) files
    let said ← ExceptT.lift <| IO.FS.withTempDir fun tmp => do
      -- (a name that a Python package can have)
      let d := tmp / "generated"
      IO.FS.createDirAll d
      match ← t.shared o mod d all with
      | .error e => return some e
      | .ok all =>
      for (p, text) in t.compile.beside o ++ all do
        if let some dir := (d / p).parent then IO.FS.createDirAll dir
        IO.FS.writeFile (d / p) text
      for c in t.compile.run (all.map (·.1)) do
        let some exe ← c.cmds.findSomeM? fun (cmd, args) => return (← tool? out cmd).map (·, cmd, args)
          | if c.optional then
              IO.eprintln s!"note: {t.name}: {(c.cmds.map (·.1)).headD ""} isn't installed, so --compile did without it"
              continue
            return some s!"--compile needs {" or ".intercalate (c.cmds.map (·.1))}, which is neither on PATH nor in {out}'s project"
        let (path, cmd, args) := exe
        let r ← try IO.Process.output { cmd := path, args := args.toArray, cwd := some (if t.compile.outside then tmp else d) } catch e => return some s!"{cmd}: {e}"
        if r.exitCode != 0 then
          if cmd == "cargo" && ["no matching package named", "failed to download", "failed to get `", "Could not resolve host"].any (has r.stderr) then
            return some s!"cargo couldn't get the crates that the Rust code uses (num-bigint, num-integer and num-traits): `cargo fetch` in a crate that has them, with a network, leaves them where --compile finds them. Nothing was written. It said:\n{r.stderr.trimAscii}"
          return some s!"{cmd} doesn't take the {t.name} code. Nothing was written. This is a bug of leanto's, or of the {cmd} here: please report it, with the function. It said:\n{(((r.stdout ++ r.stderr).replace (d.toString ++ "/") "").replace (if t.compile.outside then "generated/" else d.toString) "").trimAscii}"
      return none
    if let some why := said then refuse mod why
    IO.eprintln s!"leanto: {mod}: the {t.name} code compiles"

end Leanto.Cli.Gen
