import Leanto.Cli.Gen
import Leanto.Cli.SchemaCmd
import Leanto.ModelFiles
import Leanto.Toml

/-!
# The model convention: `leanto models`, `leanto model new`

A project adopting the convention has `leanto.toml` at its Lean project
root (`prefix`, `[out]`, `[defaults]`, `[model.<Name>]`) and one folder per
model holding `Api.lean` (its `@[leanto]` exports), `Spec.lean`,
`Proof.lean`, `schema.json` and optionally `Internal.lean`. This file is
its checker (`models check`), writer (`models update`), lister (`models`)
and scaffolder (`model new`); the heavy lifting is `gen`'s (run as a
subprocess, so each model is generated exactly as plain `gen` would).

Without `leanto.toml` the commands change nothing and say how to adopt
the convention; plain `leanto gen` is unaffected.
-/
namespace Leanto.Cli.ModelsCmd

open Lean System Leanto.Toml

def usage : String :=
  "usage: leanto models                        each model, its dependencies, targets and require-spec level\n" ++
  "       leanto models check [--json] [Model...]\n" ++
  "                                           build, check proofs, generate to scratch and compare; --json: one object with\n" ++
  "                                           each model's outcome and every problem, with its place, in place of the text\n" ++
  "       leanto models update [Model...]     the same, writing code to [out] and schema.json per model\n" ++
  "       leanto models update --without-proofs [Model...]\n" ++
  "                                           write the code from the rules alone, while a proof is broken: don't commit it\n" ++
  "                                           --compile, of either: the languages' own compilers read the code before it is written\n" ++
  "                                           --jobs N, of either: N models at once (default: by the cores and the free memory, 4 at most)\n" ++
  "       leanto model new <Name>             write <Name>/{Api,Spec,Proof,Machine}.lean and its lakefile entry, then update it"

def langCodes : List String := ["ts", "rb", "py", "go", "rs", "java"]

/-- `--require-spec` levels, weakest first. -/
def levelRank : String → Nat
  | "none" => 0 | "any" => 1 | "one" => 2 | "all" => 3 | _ => 99

def identOk (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun ch => ch.isAlphanum || ch == '_')
  | [] => false

/-! ## leanto.toml -/

structure ModelCfg where
  targets : Option (List String) := none
  requireSpec : Option String := none
  reason : String := ""

structure Cfg where
  rootPrefix : String := ""
  outs : List (String × String) := []
  defaultsTargets : Option (List String) := none
  machinesTier : String := ""
  machinesJobs : Nat := 0
  tsImports : String := ""
  goModule : String := ""
  crateName : String := ""
  noGoMod : Bool := false
  javaPackage : String := ""
  rbNamespace : String := ""
  models : List (String × ModelCfg) := []

def Cfg.modelCfg (c : Cfg) (m : String) : ModelCfg :=
  ((c.models.find? (·.1 == m)).map (·.2)).getD {}

def Cfg.targetsOf (c : Cfg) (m : String) : List String :=
  (c.modelCfg m).targets.or c.defaultsTargets |>.getD
    (langCodes.filter fun l => (c.outs.find? (·.1 == l)).isSome)

def Cfg.levelOf (c : Cfg) (m : String) : String :=
  (c.modelCfg m).requireSpec.getD "all"

def Cfg.reasonOf (c : Cfg) (m : String) : String :=
  (c.modelCfg m).reason

def Cfg.outOf (c : Cfg) (lang : String) : Option String :=
  ((c.outs.find? (·.1 == lang)).map (·.2))

abbrev TomlVal := Leanto.Toml.Value

structure Raw where
  cfg : Cfg := {}
  sect : String := ""
  seenSections : List String := []
  seenKeys : List String := []

def setModel (r : Raw) (m : String) (f : ModelCfg → ModelCfg) : Raw :=
  let ms := r.cfg.models
  let ms := if ms.any (·.1 == m) then ms.map fun (n, c) => if n == m then (n, f c) else (n, c)
    else ms ++ [(m, f {})]
  { r with cfg := { r.cfg with models := ms } }

def targetsError (what : String) (xs : List String) : Option String :=
  let bad := xs.find? fun l => !langCodes.contains l
  match bad with
  | some l => some s!"leanto.toml: unknown language \"{l}\" in {what} (want one of {", ".intercalate langCodes})"
  | none =>
    if xs.eraseDups.length == xs.length then none
    else some s!"leanto.toml: {what} names a language twice"

def cfgError (c : Cfg) : Option String :=
  if !(c.rootPrefix.isEmpty || (c.rootPrefix.splitOn ".").all identOk) then
    some s!"leanto.toml: prefix \"{c.rootPrefix}\": a namespace (identifiers joined by `.`), or empty"
  else
    let badLang := c.outs.find? fun (lang, _) => !langCodes.contains lang
    match badLang with
    | some (lang, _) => some s!"leanto.toml: unknown language \"{lang}\" in [out] (want one of {", ".intercalate langCodes})"
    | none =>
    match c.defaultsTargets with
    | some xs =>
      match targetsError "defaults.targets" xs with
      | some e => some e
      | none => rest
    | none => rest
where
  rest : Option String :=
    if !(c.machinesTier.isEmpty || ["routine", "extended"].contains c.machinesTier) then
      some s!"leanto.toml: defaults.tier \"{c.machinesTier}\": routine or extended"
    else
    if !(c.tsImports.isEmpty || ["ts", "js", "bare"].contains c.tsImports) then
      some s!"leanto.toml: ts-imports \"{c.tsImports}\": ts, js or bare"
    else
      let bad := c.models.findSome? fun (m, mc) =>
        match mc.targets with
        | some xs => targetsError s!"model.{m}.targets" xs
        | none => none
      match bad with
      | some e => some e
      | none =>
        let bad2 := c.models.findSome? fun (m, mc) =>
          match mc.requireSpec with
          | none => none
          | some lv =>
            if !["none", "any", "one", "all"].contains lv then
              some s!"leanto.toml: model.{m}.require-spec \"{lv}\": none, any, one or all"
            else if levelRank lv < levelRank "all" && mc.reason.trimAscii.isEmpty then
              some s!"leanto.toml: model {m}: require-spec is lowered to \"{lv}\" without a reason: add `reason = \"...\"` in [model.{m}] (the convention proves every exported function by default)"
            else none
        bad2

def validateCfg (c : Cfg) : Except String Cfg :=
  match cfgError c with
  | some e => .error e
  | none => .ok c

/-- Parse `leanto.toml`: the subset the convention uses. Unknown keys,
sections, models and languages are refused, naming the key. -/
def parseToml (text : String) : Except String Cfg := do
  let mut r : Raw := {}
  let mut err : Option String := none
  for (rawLine, idx) in text.splitOn "\n" |>.zipIdx do
    unless err.isSome do
      let line := (stripComment rawLine).trimAscii.toString
      if !line.isEmpty then
        let loc := s!"leanto.toml:{idx + 1}"
        if line.startsWith "[" then
          if !(line.endsWith "]" && line.length > 2) then
            err := some s!"{loc}: malformed section {line}"
          else
            let sect := ((line.drop 1).dropEnd 1).toString.trimAscii.toString
            if r.seenSections.contains sect then
              err := some s!"{loc}: duplicate section [{sect}]"
            else
              r := { r with sect := sect, seenSections := sect :: r.seenSections }
              if sect == "out" || sect == "defaults" then pure ()
              else if sect.startsWith "model." then
                let m := (sect.drop 6).toString
                if identOk m then r := setModel r m id
                else err := some s!"{loc}: unknown section [{sect}] (a model name is one identifier)"
              else err := some s!"{loc}: unknown section [{sect}] (want [out], [defaults] or [model.<Name>])"
        else
          let parts := line.splitOn "="
          if parts.length < 2 then
            err := some s!"{loc}: expected `key = value` or `[section]`, got {line}"
          else
            let key := (parts.headD "").trimAscii.toString
            let vtok := ("=".intercalate parts.tail).trimAscii.toString
            let seenKey := r.sect ++ "." ++ key
            if r.seenKeys.contains seenKey then
              err := some s!"{loc}: duplicate key \"{key}\""
            else
              r := { r with seenKeys := seenKey :: r.seenKeys }
              match parseValue vtok with
              | .error e => err := some s!"{loc}: key \"{key}\": {e}"
              | .ok val =>
                let sectName := if r.sect.isEmpty then "the top level" else s!"[{r.sect}]"
                let asStr : Option String := match val with | .s s => some s | _ => none
                let asArr : Option (List String) := match val with | .arr a => some a | _ => none
                let asBool : Option Bool := match val with | .b b => some b | _ => none
                let asNat : Option Nat := match val with | .n n => some n | _ => none
                let wantStr := s!"{loc}: key \"{key}\" in {sectName} wants a string"
                match r.sect with
                | "" =>
                  match key, asStr with
                  | "prefix", some s => r := { r with cfg := { r.cfg with rootPrefix := s } }
                  | "prefix", _ => err := some wantStr
                  | _, _ => err := some s!"{loc}: unknown key \"{key}\" in {sectName}"
                | "out" =>
                  match asStr with
                  | some s =>
                    if s.isEmpty then err := some s!"{loc}: key \"{key}\" in [out]: give a folder"
                    else r := { r with cfg := { r.cfg with outs := r.cfg.outs ++ [(key, s)] } }
                  | none => err := some wantStr
                | "defaults" =>
                  match key with
                  | "targets" => match asArr with
                    | some a => r := { r with cfg := { r.cfg with defaultsTargets := some a } }
                    | none => err := some s!"{loc}: key \"{key}\" in {sectName} wants an array of strings"
                  | "tier" => match asStr with
                    | some v => r := { r with cfg := { r.cfg with machinesTier := v } }
                    | none => err := some wantStr
                  | "jobs" => match asNat with
                    | some nv => r := { r with cfg := { r.cfg with machinesJobs := nv } }
                    | none => err := some s!"{loc}: key \"{key}\" in {sectName} wants a number"
                  | "ts-imports" => match asStr with
                    | some s => r := { r with cfg := { r.cfg with tsImports := s } }
                    | none => err := some wantStr
                  | "go-module" => match asStr with
                    | some s => r := { r with cfg := { r.cfg with goModule := s } }
                    | none => err := some wantStr
                  | "no-go-mod" => match asBool with
                    | some b => r := { r with cfg := { r.cfg with noGoMod := b } }
                    | none => err := some s!"{loc}: key \"{key}\" in {sectName} wants true or false"
                  | "package" => match asStr with
                    | some s => r := { r with cfg := { r.cfg with javaPackage := s } }
                    | none => err := some wantStr
                  | "crate-name" => match asStr with
                    | some s =>
                      if Leanto.Cli.Gen.crateNameOk s then r := { r with cfg := { r.cfg with crateName := s } }
                      else err := some s!"{loc}: key \"{key}\": a crate's name is of ASCII letters, digits, - and _, starts with a letter, and is no word of Rust's or name of a crate that the code uses"
                    | none => err := some wantStr
                  | "rb-namespace" => match asStr with
                    | some s => r := { r with cfg := { r.cfg with rbNamespace := s } }
                    | none => err := some wantStr
                  | _ => err := some s!"{loc}: unknown key \"{key}\" in {sectName}"
                | sect =>
                  if sect.startsWith "model." then
                    let m := (sect.drop 6).toString
                    match key with
                    | "targets" => match asArr with
                      | some a => r := setModel r m (fun c => { c with targets := some a })
                      | none => err := some s!"{loc}: key \"{key}\" in {sectName} wants an array of strings"
                    | "require-spec" => match asStr with
                      | some s => r := setModel r m (fun c => { c with requireSpec := some s })
                      | none => err := some wantStr
                    | "reason" => match asStr with
                      | some s => r := setModel r m (fun c => { c with reason := s })
                      | none => err := some wantStr
                    | _ => err := some s!"{loc}: unknown key \"{key}\" in {sectName}"
                  else err := some s!"{loc}: unknown key \"{key}\" in {sectName}"
  match err with
  | some e => .error e
  | none => validateCfg r.cfg

/-! ## Discovery and lakefile coverage -/

structure ModelInfo where
  name : String
  /-- Module names (`<Model>.Api`, ...), Api first, then alphabetical. -/
  modules : List String
  dir : FilePath
deriving Inhabited

def modelModules (dir : FilePath) (model : String) : IO (List String) := do
  let entries ← try pure (← dir.readDir) catch _ => pure #[]
  let files := (entries.toList.filterMap fun e =>
    if e.path.extension == some "lean" then e.path.fileName.map (fun s => (s.dropEnd 5).toString) else none)
  let names := (files.eraseDups).mergeSort (· < ·)
  let ordered := (if names.contains "Api" then ["Api"] else []) ++ names.filter (· != "Api")
  return ordered.map (model ++ "." ++ ·)

def discover (root : FilePath) : IO (List ModelInfo) := do
  let entries ← try pure (← root.readDir) catch _ => pure #[]
  let mut out : List ModelInfo := []
  for e in entries.qsort (fun a b => a.path.fileName.getD "" < b.path.fileName.getD "") do
    let name := e.path.fileName.getD ""
    if name.startsWith "." || name.isEmpty then continue
    unless ← e.path.isDir do continue
    unless ← (e.path / "Api.lean").pathExists do continue
    out := out ++ [⟨name, ← modelModules e.path name, e.path⟩]
  return out

/-- Whether the Lean project has the source of `mod`: in its folder, or in one that a library has as its `srcDir`. -/
partial def hasSource (root : FilePath) (mod : String) : IO Bool := do
  let file : FilePath := (mkFilePath (mod.splitOn ".")).addExtension "lean"
  let rec look (fuel : Nat) (dir : FilePath) : IO Bool := do
    if ← (dir / file).pathExists then return true
    if fuel == 0 then return false
    for e in ← (try dir.readDir catch _ => pure #[]) do
      if e.fileName.startsWith "." || ["node_modules", "target", "build"].contains e.fileName then continue
      -- (a link can lead back)
      if (← (try e.path.symlinkMetadata catch _ => e.path.metadata)).type matches .dir then if ← look (fuel - 1) e.path then return true
    return false
  look 6 root

structure LakeLib where
  name : String
  roots : List String

def blockStrArr (block : String) (key : String) : List String :=
  let lines := block.splitOn "\n"
  match lines.find? (·.trimAscii.toString.startsWith (key ++ " =")) with
  | none => []
  | some l =>
    let rhs := ("=".intercalate (l.splitOn "=").tail).trimAscii.toString
    match parseValue rhs with
    | .ok (.arr xs) => xs
    | _ => []
  -- the match returns directly below via the `_` fallback

def blockStr (block key : String) : Option String :=
  let lines := block.splitOn "\n"
  lines.findSome? fun l =>
    let l := l.trimAscii.toString
    if l.startsWith (key ++ " =") then
      match parseValue (("=".intercalate (l.splitOn "=").tail).trimAscii.toString) with
      | .ok (.s s) => some s
      | _ => none
    else none

def lakeLibs (root : FilePath) : IO (List LakeLib) := do
  let some text ← (try pure (some (← IO.FS.readFile (root / "lakefile.toml"))) catch _ => pure none)
    | return []
  return (text.splitOn "[[lean_lib]]").drop 1 |>.filterMap fun b =>
    (blockStr b "name").map fun n =>
      let roots := blockStrArr b "roots"
      let globs := blockStrArr b "globs" |>.map fun g =>
        if g.endsWith ".+" then (g.dropEnd 2).toString else g
      ⟨n, if roots.isEmpty && globs.isEmpty then [n] else roots ++ globs⟩

def libCovers (lib : LakeLib) (mod : String) : Bool :=
  lib.roots.any fun r => mod == r || mod.startsWith (r ++ ".")

def libsFor (libs : List LakeLib) (mods : List String) : List String :=
  (libs.filter fun l => mods.any (libCovers l)).map (·.name) |>.eraseDups

def uncovered (libs : List LakeLib) (mods : List String) : List String :=
  mods.filter fun m => !(libs.any (libCovers · m))

/-- Machine modules present on disk (the machines convention), whether or
not anything has run them: `<Model>.Machine` for a discovered model
folder holding `Machine.lean`, plus `Machines.<Name>.Machine`. Shared
by the final lines of `models check`/`update`, which do not run them. -/
def machineModulesOnDisk (root : FilePath) (found : List ModelInfo) : IO (List String) := do
  let mut out : List String := []
  for m in found do
    if ← (m.dir / "Machine.lean").pathExists then out := out ++ [m.name ++ ".Machine"]
  let md := root / "Machines"
  if ← md.isDir then
    let entries ← try pure (← md.readDir) catch _ => pure #[]
    for e in entries.qsort (fun a b => a.path.fileName.getD "" < b.path.fileName.getD "") do
      let name := e.path.fileName.getD ""
      if name.startsWith "." || name.isEmpty then continue
      unless ← e.path.isDir do continue
      if ← (e.path / "Machine.lean").pathExists then
        out := out ++ ["Machines." ++ name ++ ".Machine"]
  return out.eraseDups

/-! ## Running steps -/

def rootAbs : IO (Except String FilePath) := do
  let r := ((← Leanto.Cli.rootRef.get).getD ".")
  if ← r.isDir then return .ok (← IO.FS.realPath r)
  return .error s!"{r}: not a directory (pass --root <the Lean project>)"

def selfExe : IO String := return (← IO.appPath).toString

/-- Run a command in `cwd`, capturing output. -/
def runCmd (cmd : List String) (cwd : FilePath) (env : Array (String × Option String) := #[]) : IO (UInt32 × String × String) := do
  let out ← try IO.Process.output { cmd := cmd.headD "", args := cmd.tail.toArray, cwd := some cwd, env := (← Report.childEnv) ++ env }
    catch e => return (1, "", s!"{cmd.headD ""}: {e}")
  return (out.exitCode, out.stdout, out.stderr)

def showRun (out err : String) : IO Unit := do
  let (out, err) := (← Report.quiet out, ← Report.quiet err)
  unless out.isEmpty do IO.print out
  unless err.isEmpty do IO.eprint err

def failStep (model step detail : String) : String :=
  s!"error: model {model}: step {step} failed: {detail}"

/-- What each model of this run came to, and where the first that failed did: for `--json`. -/
initialize results : IO.Ref (Array Json) ← IO.mkRef #[]

/-- Says that a model failed at a step, and why. -/
def failed (model step detail : String) : IO Unit := do
  IO.eprintln (failStep model step detail)
  -- (what a build or a gen finds has its own places)
  if ["schema", "schema diff", "generated code", "namespace"].contains step then
    Report.problem "stale" [("model", .str model), ("step", .str step), ("text", .str detail)]
  results.modify (·.push (Json.mkObj [("model", .str model), ("ok", false), ("step", .str step), ("detail", .str detail)]))

def guidance (root : FilePath) : String :=
  s!"leanto: no leanto.toml in {root}: this project does not use the model convention yet, and nothing was changed.\n" ++
  "To adopt it:\n" ++
  "  - put leanto.toml at the Lean project root: an optional `prefix`, an [out] folder\n" ++
  "    per language, [defaults] targets, and [model.<Name>] per model (see `leanto models --help`);\n" ++
  "  - give each model a folder holding Api.lean (its `@[leanto]` exports), Spec.lean\n" ++
  "    and Proof.lean, schema.json beside them, and a [[lean_lib]] covering its modules;\n" ++
  "    exported names live in namespace <prefix>.<Model>;\n" ++
  "  - run `leanto models update` to write the generated code and schemas.\n" ++
  "An existing layout keeps working with plain `leanto gen` exactly as before."

def loadCfg (root : FilePath) : IO (Except String Cfg) := do
  let f := root / "leanto.toml"
  let held ← try pure (some (← IO.FS.readFile f)) catch _ => pure none
  match held with
  | none => return .error (guidance root)
  | some text =>
    match parseToml text with
    | .error e => return .error e
    | .ok c => return .ok c

def expectedNs (cfg : Cfg) (model : String) : String :=
  if cfg.rootPrefix.isEmpty then model else cfg.rootPrefix ++ "." ++ model

def checkConfigured (cfg : Cfg) (found : List ModelInfo) : Except String Unit :=
  let badModel := cfg.models.find? fun (m, _) => !(found.any (·.name == m))
  let badTargets := found.findSome? fun m =>
    let ts := cfg.targetsOf m.name
    if ts.isEmpty then
      some s!"leanto.toml: model {m.name} has no targets: add targets in [defaults] or [model.{m.name}], with an [out] folder per language"
    else
      (ts.find? fun l => (cfg.outOf l).isNone).map fun l =>
        s!"leanto.toml: model {m.name} targets {l}, but [out] has no folder for {l}: add `{l} = \"...\"` to [out]"
  match badModel, badTargets with
  | some (m, _), _ => .error s!"leanto.toml: [model.{m}]: no such model (no {m}/Api.lean in the project): remove the section or add the folder"
  | _, some e => .error e
  | _, _ => .ok ()

/-- A model's layout and lakefile coverage, or the failure text. Without `proofs` its specs and proofs needn't be there yet. -/
def layoutProblem (libs : List LakeLib) (m : ModelInfo) (proofs : Bool) : IO (Option String) := do
  let hasSpec := !proofs || (← (m.dir / "Spec.lean").pathExists)
  let hasProof := !proofs || (← (m.dir / "Proof.lean").pathExists)
  let missing := uncovered libs m.modules
  return if !hasSpec then
    some s!"missing {m.name}/Spec.lean: put the model's specs there"
  else if !hasProof then
    some s!"missing {m.name}/Proof.lean: put the proofs of {m.name}/Spec.lean there"
  else if !missing.isEmpty then
    if libs.any (·.name == m.name) then
      some <| s!"no lean_lib covers {", ".intercalate missing} in lakefile.toml: add " ++
        (", ".intercalate (missing.map fun x => s!"\"{x}\"")) ++ s!" to the roots of [[lean_lib]] name = \"{m.name}\", or replace its roots line with exactly:\nglobs = [\"{m.name}.+\"]"
    else
      some <| s!"no lean_lib covers {", ".intercalate missing} in lakefile.toml; add:\n" ++
        Leanto.ModelFiles.lakeStanza m.name m.modules
  else none

/-! ## Dependencies and namespaces (from the built Api modules) -/

/-- (dependencies with operations, namespace violations) for `models`,
from one environment importing all their Api modules. -/
unsafe def loadDeps (root : FilePath) (cfg : Cfg) (models : List ModelInfo) :
    IO (Except String (List (String × List (String × List String)) × List (String × List (String × String)))) := do
  let (sysroot, sp) ← Leanto.Host.setup (some root)
  initSearchPath sysroot sp
  Leanto.Cli.refreshBuild sysroot (models.map (fun m => (m.name ++ ".Api").toName)).toArray
  enableInitializersExecution
  let env ← try
      importModules (models.map (fun m => ({ module := (m.name ++ ".Api").toName } : Import))).toArray
        {} (trustLevel := Leanto.Cli.trustLevel) (loadExts := true)
    catch e => return .error s!"{e}"
  let mut deps : List (String × List (String × List String)) := []
  let mut bad : List (String × List (String × String)) := []
  for m in models do
    let mod := (m.name ++ ".Api").toName
    let roots ← Leanto.Cli.Gen.rootsOf env mod
    match ← Leanto.Frontend.run1 env (Leanto.Cli.Gen.computeDeps mod roots) with
    | .error e => return .error s!"model {m.name}: {e}"
    | .ok ds => deps := deps ++ [(m.name, ds.map fun d => (d.model.toString, d.ops.map toString))]
    let ns := expectedNs cfg m.name
    let outs := (Leanto.ownExportedDecls env mod).toList.filter (Leanto.isPublic env)
    let viol := outs.filterMap fun n =>
      let s := n.toString
      if s.startsWith (ns ++ ".") then none else some (s, ns)
    unless viol.isEmpty do bad := bad ++ [(m.name, viol)]
  return .ok (deps, bad)

/-- Dependencies first; a cycle is refused, naming the models in it. -/
def topoOrder (names : List String) (deps : List (String × List String)) :
    Except String (List String) := Id.run do
  let mut done : List String := []
  let mut rest := names
  while !rest.isEmpty do
    let ready := rest.filter fun m =>
      ((deps.find? (·.1 == m)).map (·.2)).getD [] |>.all fun d => !names.contains d || done.contains d
    if ready.isEmpty then
      return .error s!"dependency cycle among models: {", ".intercalate rest}"
    for m in ready do
      done := done ++ [m]
      rest := rest.erase m
  return .ok done

def outAbs (root : FilePath) (p : String) : FilePath :=
  if p.startsWith "/" then p else root / p

def genOpts (cfg : Cfg) (targets : List String) : List String :=
  (if cfg.tsImports != "" && targets.contains "ts" then ["--ts-imports", cfg.tsImports] else []) ++
  (if cfg.goModule != "" && targets.contains "go" then ["--module", cfg.goModule] else []) ++
  (if cfg.noGoMod && targets.contains "go" then ["--no-go-mod"] else []) ++
  (if cfg.javaPackage != "" && targets.contains "java" then ["--package", cfg.javaPackage] else []) ++
  (if cfg.rbNamespace != "" && targets.contains "rb" then ["--rb-namespace", cfg.rbNamespace] else [])

/-- The schema text with the model's require-spec level (and reason, when
lowered) recorded. -/
def injectSchema (text : String) (level reason : String) : Except String String :=
  match Json.parse text with
  | .error e => .error s!"generated schema is not JSON: {e}"
  | .ok j =>
    let j := j.setObjVal! "requireSpec" (.str level)
    let j := if reason.isEmpty then j else j.setObjVal! "requireSpecReason" (.str reason)
    .ok (j.pretty ++ "\n")

def walkFiles (dir : FilePath) : IO (List String) := do
  unless ← dir.isDir do return []
  let all ← dir.walkDir
  let mut out := []
  for f in all do
    let rel := f.toString
    let pre := dir.toString ++ "/"
    unless rel.startsWith pre do continue
    if rel.contains ".leanto-stage-" then continue
    let ty ← try pure (some (← f.symlinkMetadata).type) catch _ => pure (none : Option IO.FS.FileType)
    match ty with
    | some .file => out := out ++ [(rel.drop pre.length).toString]
    | _ => pure ()
  return out.mergeSort (· < ·)

def readText? (p : FilePath) : IO (Option String) := do
  try return some (← IO.FS.readFile p) catch _ => return none

/-- The models' Rust is one crate, which no one of them names: `crate-name` in leanto.toml does, or it keeps the name that it has, which
a host's code says, and a new one for several models is `api`. -/
def crateOf (root : FilePath) (cfg : Cfg) (found : List ModelInfo) : IO (Option String) := do
  if cfg.crateName != "" then return some cfg.crateName
  let oneCrate := (found.filter fun m => (cfg.targetsOf m.name).contains "rs").length > 1
  let had ← match cfg.outOf "rs" with
    | none => pure none
    | some out => do
      let some text ← readText? (outAbs root out / "Cargo.toml") | pure none
      pure <| ((text.splitOn "\n").find? (·.startsWith "name = \"")).map fun l => ((l.drop 8).takeWhile (· != '"')).toString
  return (had.filter Leanto.Cli.Gen.crateNameOk).orElse fun _ => if oneCrate then some "api" else none

/-! ## `models check` / `models update` -/

/-- Builds a model: its libraries, or with `proofs` false its rules alone, whose proofs may be broken. -/
def buildModel (root : FilePath) (libs : List LakeLib) (m : ModelInfo) (step : String) (proofs : Bool := true) :
    IO (Except String Unit) := do
  let ls := if proofs then libsFor libs m.modules else [m.name ++ ".Api"]
  if ls.isEmpty then return .ok ()
  let (code, out, err) ← runCmd (["lake", "build"] ++ ls) root
  if code == 0 then return .ok ()
  showRun out err
  let detail := s!"lake build {", ".intercalate ls} exited {code}"
  results.modify (·.push (Json.mkObj [("model", .str m.name), ("ok", false), ("step", .str step), ("detail", .str detail)]))
  return .error s!"model {m.name}: step {step} failed: {detail}"

/-- `buildModel` of them all: one build, which Lake runs at once, and where that fails, one by one, to say which model it is. -/
def buildModels (root : FilePath) (libs : List LakeLib) (ms : List ModelInfo) (proofs : Bool) : IO (Except String Unit) := do
  let ls := (ms.flatMap fun m => if proofs then libsFor libs m.modules else [m.name ++ ".Api"]).eraseDups
  if ls.isEmpty || (← runCmd (["lake", "build"] ++ ls) root).1 == 0 then return .ok ()
  for m in ms do
    if let .error e ← buildModel root libs m "build" proofs then return .error e
  return .ok ()

/-- How much memory, in bytes, is left of what this process's control groups (a container's, a service's) let it have: the least of them,
if one has a limit. `root`: where they are, and `own`: what /proc/self/cgroup says. What the kernel keeps of files is given back when it is needed. -/
def groupMemory (own : String) (root : FilePath := "/sys/fs/cgroup") : IO (Option Nat) := do
  let text (f : FilePath) : IO String := do try IO.FS.readFile f catch _ => return ""
  let num (f : FilePath) : IO (Option Nat) := return (← text f).trimAscii.toString.toNat?
  let left (d : FilePath) (max now file : String) : IO (Option Nat) := do
    let some cap ← num (d / max) | return none
    let used := (← num (d / now)).getD 0
    let kept := ((← text (d / "memory.stat")).splitOn "\n").findSome? fun l => if l.startsWith (file ++ " ") then (l.drop (file.length + 1)).toString.toNat? else none
    return some (cap - (used - kept.getD 0))
  let mut all := []
  for l in own.splitOn "\n" do
    let some path := (if l.startsWith "0::" then some (root, (l.drop 3).toString) else match l.splitOn ":" with
      | _ :: "memory" :: p => some (root / "memory", ":".intercalate p) | _ => none) | continue
    let mut d := path.1
    -- (in a container the path can be the host's: then it is the first alone that is there)
    for part in "" :: (path.2.splitOn "/").filter (!["", ".."].contains ·) do
      if part != "" then d := d / part
      all := all ++ (← left d "memory.max" "memory.current" "inactive_file").toList ++
        (← left d "memory.limit_in_bytes" "memory.usage_in_bytes" "total_inactive_file").toList
  return all.min?

/-- How many models are checked at once without `--jobs`: as many as there are cores, 4 at most, and 3 GiB of free memory for each (gen of a
large model takes up to 4, and most of them less). Where the system doesn't say (it is Linux's way), 2. -/
def defaultJobs : IO Nat := do
  let lines (f : FilePath) : IO (List String) := do try return (← IO.FS.readFile f).splitOn "\n" catch _ => return []
  let cores := (← lines "/proc/cpuinfo").countP (·.startsWith "processor")
  let free := (← lines "/proc/meminfo").findSome? fun l =>
    if l.startsWith "MemAvailable:" then ((l.splitOn " ").filter (· != ""))[1]?.bind (·.toNat?) else none
  let group ← groupMemory ("\n".intercalate (← lines "/proc/self/cgroup"))
  return match free with
    | some kb => if cores == 0 then 2 else max 1 (min (min cores 4) (min (kb * 1024) (group.getD (kb * 1024)) / (3 * 1024 * 1024 * 1024)))
    | none => 2

/-- `run` of each of `order`, `jobs` at once, each after those of `deps` that it uses. What `run` gives is done here, in that order: whether the
model is right, and what to say of it. After one that isn't, no other is begun; those that are at work are waited for. -/
partial def inOrder (jobs : Nat) (order : List String) (deps : List (String × List String)) (run : String → IO (Bool × IO Unit)) : IO Bool := do
  let uses (m : String) := ((deps.lookup m).getD []).filter fun d => d != m && order.contains d
  let mut waiting := order
  let mut running : List (String × Task (Except IO.Error (Bool × IO Unit))) := []
  let mut done : List (String × Bool × IO Unit) := []
  let mut said := order
  let mut ok := true
  while !running.isEmpty || (ok && !waiting.isEmpty) do
    if ok then
      for m in waiting do
        if running.length < max jobs 1 && (uses m).all fun d => done.any (·.1 == d) then
          waiting := waiting.filter (· != m)
          running := running ++ [(m, ← IO.asTask (run m) .dedicated)]
    let some (_, t) := running.head? | break
    let _ ← IO.waitAny (t :: running.tail.map (·.2)) (by simp)
    let mut still := []
    for (m, t) in running do
      if ← IO.hasFinished t then
        let (right, say) := match t.get with
          | .ok r => r
          | .error e => (false, failed m "files" (toString e))
        done := done ++ [(m, right, say)]
        ok := ok && right
      else still := still ++ [(m, t)]
    running := still
    while let m :: rest := said do
      let some (_, true, say) := done.find? (·.1 == m) | break
      say
      said := rest
  -- (those that are right, and then what is wrong)
  let left := said.filterMap fun m => done.find? (·.1 == m)
  for (_, right, say) in left do if right then say
  for (_, right, say) in left do unless right do say
  return ok

/-- The models that use one of `names`, by what their files import, through the project's own files too. -/
def dependents (root : FilePath) (found : List ModelInfo) (names : List String) : IO (List String) := do
  let importsOf (m : String) : IO (List String) := do
    let some text ← readText? ((mkFilePath (root.toString :: m.splitOn ".")).addExtension "lean") | return []
    let (is, _) ← try Lean.Elab.parseImports text catch _ => return []
    return is.toList.map (·.module.toString)
  let mut out := []
  for m in found do
    if names.contains m.name then continue
    let mut seen : List String := []
    let mut todo := [m.name ++ ".Api"]
    while let x :: rest := todo do
      todo := rest
      unless seen.contains x do
        seen := x :: seen
        todo := (← importsOf x) ++ rest
    if names.any fun n => seen.contains (n ++ ".Api") then out := out ++ [m.name]
  return out

/-- What the manifests in the `[out]` folders list for models that are gone: the folder, the module, its files, and whether it was a model of this
project, which Lake's build of it still says. (Another project can write into the same folder, and `gen` for a module or a language that
`leanto.toml` doesn't name.) -/
def leftOver (root : FilePath) (cfg : Cfg) (found : List ModelInfo) : IO (List (FilePath × String × List String × Bool)) := do
  let mut out := []
  for dir in (cfg.outs.map fun (_, dir) => (outAbs root dir).toString).eraseDups do
    let listed ← try Leanto.Cli.readManifest dir catch _ => pure #[]
    for o in (listed.toList.flatMap (·.2)).eraseDups do
      unless o.endsWith ".Api" && !found.any (·.name == (o.dropEnd 4).toString) do continue
      let path := o.splitOn "."
      if ← hasSource root o then continue
      let was ← ((mkFilePath ([root.toString, ".lake", "build", "lib", "lean"] ++ path)).addExtension "olean").pathExists
      out := out ++ [((dir : FilePath), o, (listed.toList.filter (·.2 == [o])).map (·.1), was)]
  return out

/-- The texts of the files that the `[out]` folders hold of these models. -/
def codeOf (root : FilePath) (cfg : Cfg) (names : List String) : IO (List (String × Option String)) := do
  let mut out := []
  for (_, dir) in cfg.outs do
    let dir := outAbs root dir
    for (p, os) in ← try Leanto.Cli.readManifest dir catch _ => pure #[] do
      if names.any fun n => os == [n ++ ".Api"] then out := out ++ [((dir / p).toString, ← readText? (dir / p))]
  return out

/-- `models check`, or `models update`: with `proofs` false, the code alone, from the rules alone. -/
unsafe def runCheckUpdate (update : Bool) (names : List String) (proofs : Bool := true) (compile := false) (jobs? : Option Nat := none) : IO UInt32 := do
  let root ← match ← rootAbs with
    | .error e => IO.eprintln e; return 2
    | .ok r => pure r
  let cfg ← match ← loadCfg root with
    | .error e => IO.eprintln e; return if e.startsWith "leanto: no leanto.toml" then 1 else 2
    | .ok c => pure c
  let found ← discover root
  match checkConfigured cfg found with
  | .error e => IO.eprintln e; return 2
  | .ok () => pure ()
  let known := found.map (·.name)
  for n in names do
    unless known.contains n do
      IO.eprintln s!"leanto: unknown model {n} (want one of {", ".intercalate known})"; return 2
  let selected := if names.isEmpty then known else names
  let libs ← lakeLibs root
  for m in found.filter (fun m => selected.contains m.name) do
    match ← layoutProblem libs m proofs with
    | some e => failed m.name "check" e; return 1
    | none => pure ()
  let byName (n : String) : ModelInfo := (found.find? (·.name == n)).get!
  if let .error e ← buildModels root libs (selected.map byName) proofs then IO.eprintln e; return 1
  let (depsOps, nsBad) ← match ← loadDeps root cfg (found.filter (fun m => selected.contains m.name)) with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok r => pure r
  let depNames := depsOps.map fun (a, bs) => (a, bs.map (·.1))
  -- close under dependencies (building any newly found ones, then reloading)
  let mut wanted := selected
  let mut allDeps := depNames
  let mut allBad := nsBad
  let mut allOps := depsOps
  let mut iter := 0
  while iter < 4 do
    iter := iter + 1
    let extra := (allDeps.flatMap (·.2)).eraseDups.filter (!wanted.contains ·)
    unless extra.isEmpty do
      for d in extra do
        unless known.contains d do
          IO.eprintln s!"error: a model depends on {d}, which is not a model here (no {d}/Api.lean)"; return 1
      for m in found.filter (fun m => extra.contains m.name) do
        match ← layoutProblem libs m proofs with
        | some e => failed m.name "check" e; return 1
        | none => pure ()
      if let .error e ← buildModels root libs (found.filter fun m => extra.contains m.name) proofs then IO.eprintln e; return 1
      wanted := wanted ++ extra
      let (d2, b2) ← match ← loadDeps root cfg (found.filter (fun m => wanted.contains m.name)) with
        | .error e => IO.eprintln s!"error: {e}"; return 1
        | .ok r => pure r
      allDeps := d2.map fun (a, bs) => (a, bs.map (·.1)); allBad := b2; allOps := d2
  let order ← match topoOrder wanted allDeps with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok o => pure o
  for (m, viol) in allBad do
    unless wanted.contains m do continue
    for (decl, ns) in viol do
      let what := s!"export {decl} is outside its namespace {ns}: move it into namespace {ns}"
      if proofs then failed m "namespace" what else IO.eprintln s!"warning: model {m}: {what}, or `models update` refuses it"
    if proofs then return 1
  -- the scratch folder (shared by all models: cross-model imports need the
  -- dependencies' files beside the dependents')
  let pid ← IO.Process.getPID
  let scratch := root / ".lake" / s!"leanto-models-scratch-{pid}"
  try IO.FS.removeDirAll scratch catch _ => pure ()
  IO.FS.createDirAll scratch
  let cleanup := try IO.FS.removeDirAll scratch catch _ => pure ()
  let exe ← selfExe
  let was ← if update && !names.isEmpty then codeOf root cfg order else pure []
  -- once the named models are written: those that use one that changed, whose code goes by what it was
  let thenDependents : IO UInt32 := do
    if !update || names.isEmpty || (← codeOf root cfg order) == was then return 0
    match ← dependents root found order with
    | [] => return 0
    | ds =>
      IO.println s!"leanto models update: {", ".intercalate ds} use{if ds.length == 1 then "s" else ""} what changed, so {if ds.length == 1 then "its" else "their"} code is written again too"
      let code ← runCheckUpdate update ds proofs compile jobs?
      if code != 0 then IO.eprintln s!"error: the code of {", ".intercalate ds} is stale: it goes by what {", ".intercalate names} was before: correct what is said above, and run this again for {if ds.length == 1 then "it" else "them"}"
      return code
  if names.isEmpty then
    for (dir, o, files, was) in ← leftOver root cfg found do
      let m := (o.dropEnd 4).toString
      if !was then
        IO.eprintln s!"note: {dir} holds the code of {m}, which is no model here. If it was one, delete its files ({", ".intercalate files}) and its lines in {dir / Leanto.Cli.manifestName}"
      else if update then
        Leanto.Cli.writeOut dir #[] (some o)
        IO.println s!"removed from {dir}: the code of {m}, which is no model here any more ({", ".intercalate files})"
      else
        failed m "generated code" s!"{dir}: holds the code of {m}, which is no model here any more ({", ".intercalate files}): run `leanto models update`, which removes it"
        cleanup; return 1
  let crate ← crateOf root cfg found
  let done (m : String) := Json.mkObj [("model", .str m), ("ok", true), ("targets", toJson (cfg.targetsOf m)), ("requireSpec", .str (cfg.levelOf m))]
  let made ← IO.mkRef ([] : List (String × String))
  let jobs ← match jobs? with | some n => pure n | none => defaultJobs
  let wrong (say : IO Unit) : IO (Bool × IO Unit) := return (false, say)
  let run (mname : String) : IO (Bool × IO Unit) := do
    let m := byName mname
    let targets := cfg.targetsOf mname
    let level := cfg.levelOf mname
    let reason := if levelRank level < levelRank "all" then cfg.reasonOf mname else ""
    if proofs then
      let (cc, co, ce) ← runCmd [exe, "--root", root.toString, "check",
        mname ++ ".Spec", mname ++ ".Proof"] root
      if cc != 0 then
        return ← wrong do
          showRun co ce
          failed mname "check" s!"leanto check {mname}.Spec {mname}.Proof exited {cc}"
    let schemaTmp := scratch / s!"schema-{mname}.json"
    let outs := targets.map fun l =>
      if update then outAbs root ((cfg.outOf l).getD "") else scratch / l
    let genArgs := [exe, "--root", root.toString, "gen", mname ++ ".Api"] ++
      (targets.zip outs).flatMap (fun (l, o) => ["--to", l, "--out", o.toString]) ++
      (if !proofs then [] else ["--proofs", mname ++ ".Spec", mname ++ ".Proof"] ++
        (if level == "none" then [] else [s!"--require-spec={level}"]) ++ ["--emit-schema", schemaTmp.toString]) ++ genOpts cfg targets ++
      (if compile then ["--compile"] else []) ++
      (match crate with | some n => if targets.contains "rs" then ["--crate-name", n] else [] | none => [])
    let (gc, go, ge) ← runCmd genArgs root #[("LEANTO_OUT_LOCK", some (scratch / "lock").toString)]
    if gc != 0 then
      return ← wrong do
        showRun go ge
        failed mname "gen" s!"leanto gen {mname}.Api exited {gc}"
    unless proofs do
      return (true, IO.println s!"model {mname}: build, gen ok ({", ".intercalate targets}; proofs not checked)")
    let some schemaText ← readText? schemaTmp
      | wrong (failed mname "gen" "no schema was emitted")
    let injected ← match injectSchema schemaText level reason with
      | .error e => return ← wrong (failed mname "gen" e)
      | .ok s => pure s
    if update then
      IO.FS.writeFile (m.dir / "schema.json") injected
    else
      made.modify ((mname, injected) :: ·)
    return (true, do
      IO.println s!"model {mname}: build, check, gen ok ({", ".intercalate targets}; require-spec {level})"
      if update then results.modify (·.push (done mname)))
  unless ← inOrder jobs order allDeps run do cleanup; return 1
  let schemas ← made.get
  unless proofs do
    IO.println s!"leanto models update --without-proofs: wrote the code of {order.length} model(s) from the rules alone; no spec or proof was checked and no schema.json written. Don't commit it: finish with `leanto models update`"
    cleanup; return ← thenDependents
  if update then
    let unread := if compile then "" else ", and no compiler has read it: --compile has the languages' own do that"
    IO.println s!"leanto models update: {order.length} model(s) updated"
    let machines ← machineModulesOnDisk root found
    if machines.isEmpty then
      IO.println s!"leanto models update: wrote the generated code and schema.json (proofs checked above; committed-vs-generated was not compared, it was just written{unread}); no machines discovered (<Model>/Machine.lean, Machines/<Name>/Machine.lean), so no machines were run"
    else
      IO.println s!"leanto models update: wrote the generated code and schema.json (proofs checked above; committed-vs-generated was not compared, it was just written{unread}); machines present but NOT run here ({", ".intercalate machines}: `leanto machines check`)"
    cleanup
    return ← thenDependents
  -- check: schema diff + byte equality, then generated code equality
  for mname in order do
    let m := byName mname
    let newText := ((schemas.find? (·.1 == mname)).map (·.2)).getD ""
    let some committed ← readText? (m.dir / "schema.json")
      | failed mname "schema" s!"{mname}/schema.json is missing: run `leanto models update`"; cleanup; return 1
    match Json.parse committed, Json.parse newText with
    | .ok cj, .ok nj =>
      let (bad, good) := Leanto.Cli.SchemaCmd.diffSchemas cj nj
      unless bad.isEmpty do
        for l in bad do IO.eprintln l
        for l in good do IO.eprintln l
        failed mname "schema diff" "incompatible changes above; run `leanto models update` only if they are intended"
        cleanup; return 1
    | _, _ => pure ()
    unless committed == newText do
      failed mname "schema" s!"{mname}/schema.json differs from the generated schema: run `leanto models update {mname}`"
      cleanup; return 1
  for mname in order do
    let targets := cfg.targetsOf mname
    for l in targets do
      let outDir := outAbs root ((cfg.outOf l).getD "")
      let scratchLang := scratch / l
      let rels ← walkFiles scratchLang
      -- the Rust crate's lib.rs names every module in it: a subset check
      -- (one model and its dependencies) cannot equal the full crate's
      -- (its own files: a changed one is said of the model that it is of)
      let its := (← Leanto.Cli.readManifest scratchLang).toList.filterMap fun (p, os) => if os.contains (mname ++ ".Api") then some p else none
      for rel in rels.filter fun r => its.contains r && (r != "src/lib.rs" || names.isEmpty) do
        let some disk ← readText? (outDir / rel)
          | failed mname "generated code" s!"{outDir / rel}: missing (run `leanto models update`)"; cleanup; return 1
        let some fresh ← readText? (scratchLang / rel)
          | continue
        unless disk == fresh do
          failed mname "generated code" s!"{outDir / rel}: differs from what leanto generates (hand-edited, or stale): run `leanto models update`"
          cleanup; return 1
      -- files the manifest owns for this model must still be generated
      let man ← try pure (some (← IO.FS.lines (outDir / ".leanto-files"))) catch _ => pure none
      for line in (man.getD #[]).toList do
        let (p, owners) := Leanto.Cli.manifestEntry line
        unless owners.contains (mname ++ ".Api") do continue
        unless rels.contains p do
          failed mname "generated code" s!"{outDir / p}: no longer generated: run `leanto models update`"
          cleanup; return 1
  IO.println s!"leanto models check: {order.length} model(s) ok"
  for m in order do results.modify (·.push (done m))
  let machines ← machineModulesOnDisk root found
  if machines.isEmpty then
    IO.println "leanto models check: built the models, checked their proofs (Spec/Proof), and compared the schema and generated code with the committed copies; no machines discovered (<Model>/Machine.lean, Machines/<Name>/Machine.lean), so no machines were run (`leanto machines check` runs them)"
  else
    IO.println s!"leanto models check: built the models, checked their proofs (Spec/Proof), and compared the schema and generated code with the committed copies; machines present but NOT run here ({", ".intercalate machines}: `leanto machines check`)"
  cleanup
  return 0

/-! ## `leanto models` and `leanto model new` -/

unsafe def runList : IO UInt32 := do
  let root ← match ← rootAbs with
    | .error e => IO.eprintln e; return 2
    | .ok r => pure r
  let cfg ← match ← loadCfg root with
    | .error e => IO.eprintln e; return 0
    | .ok c => pure c
  let found ← discover root
  match checkConfigured cfg found with
  | .error e => IO.eprintln e; return 2
  | .ok () => pure ()
  IO.println s!"prefix: {if cfg.rootPrefix.isEmpty then "(none)" else cfg.rootPrefix}"
  let deps ← match ← loadDeps root cfg found with
    | .ok (d, _) => pure d
    | .error e =>
      IO.eprintln s!"(dependencies unavailable: {e}; run `leanto models update` to build first)"
      pure []
  for m in found do
    let level := cfg.levelOf m.name
    let reason := cfg.reasonOf m.name
    IO.println s!"model {m.name}"
    IO.println s!"  targets: {", ".intercalate (cfg.targetsOf m.name)}"
    IO.println (s!"  require-spec: {level}" ++
      (if levelRank level < levelRank "all" && !reason.isEmpty then s!" (reason: {reason})" else ""))
    let ds := ((deps.find? (·.1 == m.name)).map (·.2)).getD []
    if ds.isEmpty then IO.println "  dependencies: none"
    else for (d, ops) in ds do
      IO.println s!"  depends on: {d} ({", ".intercalate ops})"
  return 0

/-- The lakefile with the library `name` among its default targets, if it has them on one line, and whether it is one. -/
def addDefaultTarget (text name : String) : String × Bool := Id.run do
  let lines := text.splitOn "\n"
  -- (the package's keys are before the first table)
  let some i := (lines.takeWhile fun l => !l.startsWith "[").findIdx? (·.startsWith "defaultTargets") | return (text, false)
  let l := lines[i]!
  if (l.splitOn s!"\"{name}\"").length > 1 then return (text, true)
  let [pre, post] := l.splitOn "]" | return (text, false)
  let pre := pre.trimAsciiEnd.toString
  let sep := if pre.endsWith "[" then "" else if pre.endsWith "," then " " else ", "
  return ("\n".intercalate (lines.set i s!"{pre}{sep}\"{name}\"]{post}"), true)

unsafe def runNew (name : String) : IO UInt32 := do
  let root ← match ← rootAbs with
    | .error e => IO.eprintln e; return 2
    | .ok r => pure r
  unless identOk name && name.front.isUpper do
    IO.eprintln s!"leanto model new {name}: a model name is one capitalised identifier"; return 2
  let cfg ← match ← loadCfg root with
    | .error e => IO.eprintln e; return 1
    | .ok c => pure c
  let dir := root / name
  if ← dir.pathExists then
    IO.eprintln s!"leanto model new {name}: {dir} already exists"; return 1
  let libs ← lakeLibs root
  if libs.any (·.name == name) then
    IO.eprintln s!"leanto model new {name}: lakefile.toml already has a lean_lib named {name}"; return 1
  let lf := root / "lakefile.toml"
  unless ← lf.pathExists do
    IO.eprintln (s!"leanto model new {name}: {lf} is missing: create the lakefile first, then add:\n" ++
      Leanto.ModelFiles.lakeStanza name [name ++ ".Api", name ++ ".Spec", name ++ ".Proof", name ++ ".Machine"])
    return 1
  let ns := expectedNs cfg name
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "Api.lean") (Leanto.ModelFiles.apiText ns)
  IO.FS.writeFile (dir / "Spec.lean") (Leanto.ModelFiles.specText name ns)
  IO.FS.writeFile (dir / "Proof.lean") (Leanto.ModelFiles.proofText name ns)
  IO.FS.writeFile (dir / "Machine.lean") (Leanto.ModelFiles.machineText ns)
  let old ← IO.FS.readFile lf
  let (old, isDefault) := addDefaultTarget old name
  let sep := if old.endsWith "\n\n" then "" else if old.endsWith "\n" then "\n" else "\n\n"
  IO.FS.writeFile lf (old ++ sep ++
    Leanto.ModelFiles.lakeStanza name [name ++ ".Api", name ++ ".Proof", name ++ ".Spec", name ++ ".Machine"])
  IO.println s!"model {name}: wrote {name}/Api.lean, {name}/Spec.lean, {name}/Proof.lean, {name}/Machine.lean and its lakefile entry"
  unless isDefault do
    IO.println s!"model {name}: lakefile.toml has no `defaultTargets` on one line to add it to: a plain `lake build` leaves it out unless you do"
  return ← runCheckUpdate true [name]

/-- `--jobs N` of the arguments, and the others. -/
def takeJobs : List String → Except String (Option Nat × List String)
  | "--jobs" :: n :: rest => match n.toNat? with
    | some (n + 1) => return (some (n + 1), (← takeJobs rest).2)
    | _ => throw "--jobs wants a number, 1 or more"
  | ["--jobs"] => throw "--jobs wants a number, 1 or more"
  | a :: rest => return ((← takeJobs rest).map id (a :: ·))
  | [] => return (none, [])

unsafe def main (args : List String) : IO UInt32 := do
  let (jobs, args) ← match args with
    | "models" :: cmd :: rest => match takeJobs rest with
      | .ok (jobs, rest) => pure (jobs, "models" :: cmd :: rest)
      | .error e =>
        let wrong : IO UInt32 := do IO.eprintln s!"leanto models {cmd}: {e}"; return 2
        if cmd == "check" && rest.contains "--json" then return ← Report.asJson wrong (return [("models", .arr #[])])
        return ← wrong
    | args => pure (none, args)
  match args with
  | ["models"] => runList
  | "models" :: "check" :: rest =>
    let compile := rest.contains "--compile"
    let rest := rest.filter (· != "--compile")
    if rest.contains "--json" then Report.asJson (runCheckUpdate false (rest.filter (· != "--json")) (compile := compile) (jobs? := jobs)) do return [("models", .arr (← results.get))]
    else runCheckUpdate false rest (compile := compile) (jobs? := jobs)
  | "models" :: "update" :: rest =>
    runCheckUpdate true (rest.filter (!["--without-proofs", "--compile"].contains ·)) (proofs := !rest.contains "--without-proofs") (compile := rest.contains "--compile") (jobs? := jobs)
  | "models" :: "--help" :: _ | "model" :: "--help" :: _ => do IO.println usage; return 0
  | ["model", "new", name] => runNew name
  | _ => do IO.eprintln usage; return 2

end Leanto.Cli.ModelsCmd
