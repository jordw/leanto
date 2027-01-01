import Leanto.Cli.ModelsCmd
import Leanto.Cli.Sheet

/-!
# `leanto lint` and `leanto api --lang`: what the rules alone say, in seconds

Both translate, as `gen` does, and prove nothing: `lint` says whether `gen` can translate the rules, before anyone writes a proof
about them; `api --lang` prints the signatures that a host calls. They need no spec, no proof and no code of an earlier `gen`, and
write nothing.

What `lint` accepts, `gen` can still refuse: a translation that can't be proved, or a spec that is missing or isn't proved.
-/
namespace Leanto.Cli.Translate
open Lean System Leanto.Cli.Gen
open Leanto.Cli.ModelsCmd (Cfg)

def lintUsage : String :=
  "usage: leanto lint [--to <lang>]... [<Model|Module>...]\n" ++
  "  whether gen can translate the rules, and if not, where and why, without a proof: run it before you prove\n" ++
  "  anything about them. With leanto.toml, every model or those named; without, name the modules. The languages\n" ++
  "  are the model's targets, or --to's; with neither, all six. Exit 0 if each translates, else 1"

def apiUsage : String :=
  "usage: leanto api --lang <lang> [<Model|Module>...] [--out <dir> [<gen's options>]]\n" ++
  "  what a host calls, as the generated code declares it: the import, the types, the functions' signatures, and\n" ++
  "  the specs that schema.json has of each. From the rules as they are now: it needs no proof and no gen.\n" ++
  "  Without leanto.toml, give --out and the options as you do to gen: the import depends on them\n" ++
  "  Of several --lang the last counts: `bin/logic api --lang py`, where the project has other languages too\n" ++
  "       leanto api <schema.json>\n" ++
  "  each operation's inputs, output, guarantees and targets, in no language's own terms"

/-- A module to translate: for which languages, into which folders. -/
structure Item where
  /-- What the user calls it: the model, or the module. -/
  name : String
  mod : Name
  targets : List (Target × FilePath)
  o : Opts
  /-- The model's folder, with its schema.json. -/
  dir : Option FilePath := none

/-- What gen would write for a module, in one language. -/
structure ForTarget where
  target : Target
  /-- Into which folder. -/
  out : FilePath
  output : Output

/-- What gen would write for a module, by language. -/
structure Translated where
  item : Item
  job : Job
  files : List ForTarget
  recursion : List String

/-- Translates and prints. With `Depth.core` it also makes the proof of the translation, which the kernel doesn't check: some of what gen can't
translate shows only there (a function that calls itself from inside of a `for`). What can't be is said as gen says it. -/
def translate (env : Environment) (it : Item) (depth : Depth := .print) : Gen.Step Translated := do
  let job ← jobOf env it.targets it.mod it.o
  let (env, x) ← job.exports
  let b ← job.build env x depth
  return { item := it, job, files := (it.targets.zip b.outputs).map fun ((target, out), output) => { target, out, output }, recursion := b.recursion }

/-- The modules that `names` are, and for which languages: the models of leanto.toml, or modules by their names. -/
def items (langs names : List String) (genArgs : List String := []) : IO (Except String (FilePath × List Item)) := do
  let root ← match ← ModelsCmd.rootAbs with
    | .error e => return .error e
    | .ok r => pure r
  let known := langs.find? fun l => !(targets.any (·.code == l))
  if let some l := known then return .error s!"unknown language {l} (want one of {", ".intercalate ModelsCmd.langCodes})"
  let targetsFor (ls : List String) (out : String → FilePath) : List (Target × FilePath) :=
    ls.filterMap fun l => (targets.find? (·.code == l)).map (·, out l)
  let all := if langs.isEmpty then ModelsCmd.langCodes else langs
  unless ← (root / "leanto.toml").pathExists do
    if names.isEmpty then return .error s!"no leanto.toml in {root}: name the modules, as you do for gen"
    -- (`--out` and gen's options, as gen is given them: from where the user is)
    let (out, genArgs) := match genArgs with | "--out" :: d :: r => (some (FilePath.mk d), r) | r => (none, r)
    let ts := targetsFor all fun l => out.getD (root / l)
    let some o := opts (ts.map (·.1)) genArgs {} | return .error s!"gen does not take {" ".intercalate genArgs}"
    return .ok (root, names.map fun n => { name := n, mod := n.toName, targets := ts, o })
  unless genArgs.isEmpty do return .error s!"leanto.toml says what {" ".intercalate genArgs} would"
  let cfg ← match ← ModelsCmd.loadCfg root with | .error e => return .error e | .ok c => pure c
  let found ← ModelsCmd.discover root
  if found.isEmpty then return .error s!"no model in {root} (a folder with an Api.lean)"
  let crate ← ModelsCmd.crateOf root cfg found
  let names := names.map fun n => if n.endsWith ".Api" then (n.dropEnd 4).toString else n
  for n in names do
    unless found.any (·.name == n) do return .error s!"unknown model {n} (want one of {", ".intercalate (found.map (·.name))})"
  let mut out := []
  for m in found do
    unless names.isEmpty || names.contains m.name do continue
    let own := cfg.targetsOf m.name
    let ls := if !langs.isEmpty then langs else if own.isEmpty then ModelsCmd.langCodes else own
    let args := ModelsCmd.genOpts cfg ls ++ (match crate with | some c => if ls.contains "rs" then ["--crate-name", c] else [] | none => [])
    let ts := targetsFor ls fun l => ModelsCmd.outAbs root ((cfg.outOf l).getD l)
    let some o := opts (ts.map (·.1)) args {} | return .error s!"leanto.toml: gen does not take {" ".intercalate args}"
    out := out ++ [{ name := m.name, mod := (m.name ++ ".Api").toName, targets := ts, o, dir := some m.dir }]
  return .ok (root, out)

/-- The build of the modules' rules (of no spec and no proof), loaded once for them all. -/
unsafe def load (root : FilePath) (its : List Item) : IO Environment := do
  let (sysroot, sp) ← Leanto.Host.setup (some root)
  initSearchPath sysroot sp
  Leanto.Cli.refreshBuild sysroot (its.map (·.mod)).toArray
  -- (what gen loads: a translation names definitions of theirs)
  let langs := (its.flatMap fun it => it.targets.map (·.1.imports)).eraseDups
  for i in langs do Leanto.Host.needs i "leanto lint"
  return (← Leanto.Cli.importMore default (its.map (·.mod) ++ langs).toArray).1

/-- `load`, and with each module what it is translated in. Of a folder's modules, which are one model, each is loaded without the others, as
gen does: what one exports would be another's too. -/
unsafe def loaded (root : FilePath) (its : List Item) : IO (List (Item × Environment)) := do
  let mut batches : List (List Item) := []
  for it in its do
    let apart (b : List Item) : Bool := b.all fun i => i.mod == it.mod || Leanto.targetModel i.mod != Leanto.targetModel it.mod
    batches := match batches.findIdx? apart with
      | some i => batches.modify i (· ++ [it])
      | none => batches ++ [[it]]
  let envs ← batches.mapM fun b => return (b, ← load root b)
  return its.filterMap fun it => (envs.find? (·.1.any (·.mod == it.mod))).map fun (_, env) => (it, env)

/-- `--to` or `--lang` and its language, once or more, and the names. -/
def parse (flag : String) : List String → Except String (List String × List String)
  | [] => .ok ([], [])
  | a :: r =>
    if a == flag then match r with
      | l :: r => (parse flag r).map fun (ls, ns) => (l :: ls, ns)
      | [] => .error s!"{flag} needs a language"
    else if a.startsWith "-" then .error s!"unknown option {a}"
    else (parse flag r).map fun (ls, ns) => (ls, a :: ns)

unsafe def lint (args : List String) : IO UInt32 := do
  if args.contains "--help" || args.contains "-h" then IO.println lintUsage; return 0
  let (langs, names) ← match parse "--to" args with
    | .error e => IO.eprintln s!"leanto lint: {e}\n{lintUsage}"; return 2
    | .ok r => pure r
  let (root, its) ← match ← items langs.eraseDups names with
    | .error e => IO.eprintln s!"leanto lint: {e}"; return 2
    | .ok r => pure r
  let mut bad := 0
  for (it, env) in ← loaded root its do
    match ← (translate env it .core).run with
    | .error _ => bad := bad + 1
    | .ok t =>
      IO.println s!"{it.name}: {t.job.roots.length} function(s) translate ({", ".intercalate (it.targets.map (·.1.code))})"
      for s in t.recursion do IO.println s!"  note: {s} (Limit what a user can pass, or make it a loop.)"
  if bad > 0 then
    IO.eprintln s!"leanto lint: {bad} of {its.length} can't be translated (above); nothing was proved or written"; return 1
  IO.println "leanto lint: these translate. gen also proves the generated text and checks your specs, and can still refuse there; nothing was written"
  return 0

/-! ## `leanto api --lang` -/

/-- The names in `p`, from the root, without `.` and `..`. -/
def partsOf (p : FilePath) : IO (List String) := do
  let here ← IO.currentDir
  let p := (if p.isAbsolute then p else here / p).normalize.toString
  -- (`out = "../src/gen"` is beside the Lean project)
  return (p.splitOn "/").foldl (fun acc c => if c == ".." then acc.dropLast else if c == "." || c.isEmpty then acc else acc ++ [c]) []

/-- `p` from the folder that the user is in: `../web/src/gen` too, and from the root only if the two have nothing in common. -/
def fromHere (p : FilePath) : IO String := do
  let rec from_ : List String → List String → List String
    | a :: as, b :: bs => if a == b then from_ as bs else (a :: as).map (fun _ => "..") ++ b :: bs
    | as, bs => as.map (fun _ => "..") ++ bs
  let (here, p) := (← partsOf (← IO.currentDir), ← partsOf p)
  return if here.head? == p.head? then "/".intercalate (from_ here p) else "/" ++ "/".intercalate p

/-- The package that the Python in `out` is: from the folder of the project that it is in (`pyproject.toml`), or else from where the user
is, and below `src` if that is where it is. -/
def pyPackage (out : FilePath) : IO String := do
  let parts ← partsOf out
  let mut top := none
  for n in [0:parts.length + 1] do
    let dir := FilePath.mk ("/" ++ "/".intercalate (parts.take n))
    for f in ["pyproject.toml", "setup.py", "setup.cfg"] do
      if ← (dir / f).pathExists then top := some n
  let below ← match top with
    | some n => pure (parts.drop n)
    | none => return ".".intercalate (afterSrc ((((← fromHere out).splitOn "/").filter fun c => c != ".." && !c.isEmpty)))
  return ".".intercalate (afterSrc below)
where
  afterSrc (l : List String) : List String := if l.contains "src" then (l.dropWhile (· != "src")).drop 1 else l

/-- A path as a module of JavaScript is imported from: a name without `.` in front is a package. -/
def tsPath (p : String) : String := if p.startsWith "/" || p.startsWith "../" then p else "./" ++ p

/-- The Ruby module that an `.rbs` file's functions are in. -/
def rbModuleOf (text : String) : String :=
  "::".intercalate <| ((text.splitOn "\n").takeWhile fun l => !(l.trimAsciiStart.startsWith "Rt:")).filterMap fun l =>
    let l := l.trimAsciiStart.toString; if l.startsWith "module " then some (l.drop 7).toString else none

/-- How the host's code imports a module's file, which is at `file`. -/
def importOf (t : Target) (o : Opts) (m : List String) (out package file text crate : String) (names types : List String) : List String :=
  match t.code with
  | "ts" =>
    let p := s!"{out}/{file}"
    let p := if o.tsImports == "ts" then p else (p.dropEnd 3).toString ++ (if o.tsImports == "js" then ".js" else "")
    [s!"import \{ {", ".intercalate (names ++ types.map ("type " ++ ·))} } from \"{tsPath p}\";"]
  | "py" =>
    let file := ((file.dropEnd 3).toString).replace "/" "."
    [s!"from {if package.isEmpty then "" else package ++ "."}{file} import {", ".intercalate (types ++ names)}"]
  | "rb" =>
    -- (the module that the file's functions are in)
    [s!"require_relative \"{out}/{file.dropEnd 3}\"", s!"# in {rbModuleOf text}, whose name is left out below"]
  | "go" => [s!"import \"{t.refer o m m}\""]
  | "java" => [s!"import {t.refer o m m};"]
  | "rs" => [s!"use {(t.refer o m m).replace "crate::" (crate.replace "-" "_" ++ "::")}::\{{", ".intercalate (types ++ names)}};"]
  | _ => []

/-- How the host's code imports the runtime, for a signature that names something of it. -/
def runtimeImport (lang : String) (o : Opts) (out package crate : String) (used : List String) : List String :=
  let named (n : String) := used.contains n
  match lang with
  | "ts" => if named "rt" then [s!"import type * as rt from \"{tsPath out}/rt{if o.tsImports == "bare" then "" else "." ++ o.tsImports}\";"] else []
  | "py" => if named "rt" then [if package.isEmpty then "import rt" else s!"from {package} import rt"] else []
  | "go" => if named "rt" then [s!"import \"{o.goModule}/rt\""] else []
  | "java" => if named "Rt" then ["import leanto.Rt;"] else []
  | "rs" =>
    let c := crate.replace "-" "_"
    (if named "rt" then [s!"use {c}::rt;"] else []) ++ (["Nat", "Int"].filter named).map fun n => s!"use {c}::rt::{n};"
  | _ => []

/-- A public function's specs, as schema.json has them. -/
def guaranteesOf (schema : Option Json) (fn : String) : List String :=
  let j := schema.getD .null
  let f := (SchemaCmd.objsOf j "functions").find? (SchemaCmd.strGet · "lean" == fn)
  (((f.map (SchemaCmd.objsOf · "guarantees")).getD []).map SchemaCmd.guarLine) ++
    (((f.map (SchemaCmd.objsOf · "testedOnly")).getD []).map fun g => "NOT proved: " ++ SchemaCmd.guarLine g) ++
    match f.bind fun f => (f.getObjValAs? (List String) "onlyAssumedBy").toOption with
    | some l => l.map fun s => s!"no promise about it, only a hypothesis mentions it: {s}"
    | none => []

unsafe def apiLang (args : List String) : IO UInt32 := do
  -- (a host's command always gives the language)
  if let some f := args.find? (·.endsWith ".json") then return ← SchemaCmd.apiCmd [f]
  let (args, genArgs) := args.span (· != "--out")
  let (langs, names) ← match parse "--lang" args with
    | .error e => IO.eprintln s!"leanto api: {e}\n{apiUsage}"; return 2
    | .ok r => pure r
  -- (the last: `bin/logic api` gives the project's, before what the user gives)
  let some lang := langs.getLast? | IO.eprintln s!"leanto api: --lang <language>\n{apiUsage}"; return 2
  let langs := [lang]
  let (root, its) ← match ← items langs names genArgs with
    | .error e => IO.eprintln s!"leanto api: {e}"; return 2
    | .ok r => pure r
  let envs ← loaded root its
  let mut bad := false
  let mut stale := false
  for (it, env) in envs, k in [0:its.length] do
    let .ok tr ← (translate env it).run | bad := true; continue
    let { target := t, out := outDir, output } :: _ := tr.files | continue
    let files := output.files
    let some (file, code) := files.head? | continue
    let lang := t.code
    let text := if lang == "rb" then ((files.find? (·.1.endsWith ".rbs")).map (·.2)).getD "" else code
    let fns := output.pub.map (·.name)
    let (types, sigs) := Sheet.sheet lang (Sheet.depthOf lang text fns) text fns
    if let some n := fns.find? fun n => !sigs.any (·.1 == n) then
      IO.eprintln s!"leanto api: {it.name}: {n} is in {file}, but its signature can't be read there, which is a bug in leanto: read the file itself"
      bad := true; continue
    let short (ls : List String) := if lang == "rb" then ls.map (·.replace s!"::{rbModuleOf text}::" "") else ls
    let (types, sigs) := (types.map short, sigs.map fun (n, ls) => (n, short ls))
    let c := if lang == "py" || lang == "rb" then "#" else "//"
    let out ← fromHere outDir
    let package ← if lang == "py" then pyPackage outDir else pure ""
    let crate := ((((files.find? (·.1 == "Cargo.toml")).map (·.2)).getD "").splitOn "\n").findSome? fun l =>
      if l.startsWith "name = \"" then some ((l.drop 8).takeWhile (· != '"')).toString else none
    let typeNames := (types.filterMap fun ls => (Sheet.declared (Sheet.marks lang) (ls.headD "")).map (·.1)).eraseDups
    if k > 0 then IO.println ""
    IO.println s!"{c} {it.name}, from Lean: {out}/{file}"
    for l in importOf t it.o (it.mod.components.map (·.toString)) out package file text (crate.getD "crate") (sigs.map (·.1)) typeNames do IO.println l
    let used := ((types ++ sigs.map (·.2)).flatten.flatMap Sheet.words).eraseDups
    for l in runtimeImport lang it.o out package (crate.getD "crate") used do IO.println l
    for d in tr.job.o.deps do
      let q := t.qualifier it.o d
      if (types ++ sigs.map (·.2)).any (·.any fun l => (l.splitOn q).length > 1) then
        IO.println s!"{c} `{q}` is {d.model}'s file, which has a sheet of its own"
    for ls in types do
      IO.println ""
      for l in ls do IO.println l
    IO.println ""
    let schema ← match it.dir with
      | some d => pure ((← ModelsCmd.readText? (d / "schema.json")).bind fun s => (Json.parse s).toOption)
      | none => pure none
    let callbacks ← callbackRoots tr.job.env tr.job.roots
    for (n, ls) in sigs do
      for l in ls do IO.println l
      for f in output.pub do
        if f.name == n then
          for g in guaranteesOf schema f.fn do IO.println s!"{c}   {g}"
          -- (or it would look like a function without specs)
          if schema.isSome && callbacks.any (·.toString == f.fn) then
            IO.println s!"{c}   (it takes a function, so schema.json leaves it and its specs out: they are in {it.name}/Spec.lean)"
    stale := stale || schema.isSome
  if stale then
    let c := if langs == ["py"] || langs == ["rb"] then "#" else "//"
    IO.println s!"\n{c} (the specs are as of the last gen: {if langs == ["ts"] then "npm run logic:gen" else "bin/logic gen"} checks them again)"
  return if bad then 1 else 0

/-- `lint`, and `api` in both its forms. -/
unsafe def main : List String → IO UInt32
  | "lint" :: rest => lint rest
  | ["api", "--help"] | ["api", "-h"] => do IO.println apiUsage; return 0
  | "api" :: rest => if rest.contains "--lang" then apiLang rest else match rest with
    | [f] => SchemaCmd.apiCmd [f]
    | _ => do IO.eprintln apiUsage; return 2
  | _ => do IO.eprintln lintUsage; return 2

end Leanto.Cli.Translate
