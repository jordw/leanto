import Lean
import Leanto

open Lean

def usage : String :=
  s!"usage: leanto [--root <dir>] <command>            <dir>: the host Lean project (default: .)
       leanto --version
       leanto list <Module>                       list declarations tagged @[leanto]
       leanto dump-lcnf <Module> [--stage stored|fresh|early] [Decl...]
                                                  print LCNF of @[leanto] defs (and extra decls)
       leanto dump-ir <Module>                    print Core IR as JSON
       leanto gen <Module> --to ts|rb|py|java|go|rs --out <dir> [--runtime file|package] [--no-codecs]
                                                  generate TypeScript, Ruby, Python, Java, Go or Rust into <dir>;
                                                  --runtime package imports the runtime installed from
                                                  {Leanto.Host.repository} at leanto's exact version
                                                  (docs/guide.md, \"Install the runtime\") instead of
                                                  writing it next to the code (the default, file);
                                                  --no-codecs skips the JSON codecs
       leanto gen <Module> --to ts ... [--ts-imports ts|js|bare]
                                                  import specifiers ending in .ts (default), .js
                                                  (tsc emit, node16/nodenext) or bare (bundlers);
                                                  --ts-runtime is another name for --runtime
       leanto gen <Module> --to go ... [--module <path>] [--no-go-mod]
                                                  the generated module's path (default leanto.gen);
                                                  --no-go-mod writes no go.mod: the packages are
                                                  part of the host's module (--module <its path>/<dir>)
       leanto check <Module|Dir>...               every Spec.* has a proof without sorry or extra axioms
       leanto summary <Module|Dir>...             Markdown summary of the specs, for a PR description"

/-- Import `mod` with environment extensions loaded: without `loadExts`, matcher
info, instances and other extension state are missing, and the LCNF passes
silently do less (e.g. `match_1` is not inlined into `cases`). -/
initialize rootRef : IO.Ref (Option System.FilePath) ← IO.mkRef none

def loadEnv (mod : Name) : IO Environment := do
  let (sysroot, sp) ← Leanto.Host.setup (← rootRef.get)
  initSearchPath sysroot sp
  importModules #[{ module := mod }] {} (trustLevel := 1024) (loadExts := true)

def runCore (env : Environment) (x : CoreM α) : IO α := do
  let (a, _) ← x.toIO { fileName := "<leanto>", fileMap := default } { env }
  return a

def dumpLcnf (mod : Name) (args : List String) : IO UInt32 := do
  let (stage, names) := match args with
    | "--stage" :: s :: rest => (Leanto.Lcnf.Stage.ofString? s, rest)
    | rest => (some .early, rest)
  let some stage := stage | IO.eprintln usage; return 2
  let env ← loadEnv mod
  runCore env <| Leanto.Lcnf.dump stage (names.toArray.map String.toName)
  return 0

/-- Lower everything reachable from the `@[leanto]` decls of `mod`; print errors. -/
def lowerModule (mod : Name) : IO (Option (Array Leanto.IR.Module)) := do
  let env ← loadEnv mod
  let (mods, errors) ← runCore env Leanto.Lower.lowerAll
  for e in errors do IO.eprintln e.render
  return if errors.isEmpty then some mods else none

def dumpIr (mod : Name) : IO UInt32 := do
  let some mods ← lowerModule mod | return 1
  IO.println (Lean.toJson mods).pretty
  return 0

def gen (mod : Name) (lang : String) (out : System.FilePath) (goModule := "leanto.gen")
    (tsImports : Leanto.Backend.TSImports.ImportStyle := .ts)
    (runtime : Leanto.Backend.Runtime.RuntimeMode := .file) (tsCodecs := true) (noGoMod := false) :
    IO UInt32 := do
  let some mods ← lowerModule mod | return 1
  -- a type parameter no field uses is an error in Rust and in strict
  -- TypeScript; it carries nothing at run time, so no language gets it
  let mods := Leanto.IR.dropUnusedTypeParams mods
  -- Java, Go and Rust options nest natively: no boxed `Option`s (IR.lean)
  let mods := if ["java", "go", "rs"].contains lang then Leanto.IR.eraseOptionBoxes mods else mods
  let mods := if lang == "rs" then Leanto.IR.dropUnitLets (Leanto.IR.dropEmptyMatches mods) else mods
  -- arrays nothing else holds, in variables, structure fields and across
  -- calls, are updated in place (Leanto/Own.lean); lists built by `::` and
  -- strings too (Leanto/InPlace.lean). Rust counts references itself,
  -- Python's tuples cannot change, JavaScript's strings are ropes
  let mods := if ["ts", "rb", "java", "go"].contains lang then Leanto.IR.Own.run mods else mods
  let mods := if lang == "rs" then mods else Leanto.IR.InPlace.inPlace
    { arrays := false, conses := true, strings := lang != "ts" } mods
  let pkg (f : Array (String × String) → Array (String × String)) (files : Array (String × String)) :=
    if runtime == .package then f files else files
  let files := match lang with
    | "rb" => pkg Leanto.Backend.Runtime.ruby (Leanto.Backend.Ruby.generate mods tsCodecs)
    | "rs" => pkg Leanto.Backend.Runtime.rust (Leanto.Backend.Rust.generate mod mods tsCodecs)
    | "py" => pkg Leanto.Backend.Runtime.python (Leanto.Backend.Python.generate mods tsCodecs)
    -- `--no-go-mod`: the packages belong to the host's own Go module, whose
    -- path `--module` extends (no nested module)
    | "go" => (Leanto.Backend.Go.generate mods goModule tsCodecs runtime).filter
        fun (p, _) => !(noGoMod && p == "go.mod")
    | "java" => pkg Leanto.Backend.Runtime.java (Leanto.Backend.Java.generate mods tsCodecs)
    | _ => Leanto.Backend.TSPackage.apply runtime (Leanto.Backend.TSCodec.generate mods tsImports tsCodecs)
  -- Two modules written to one file lose one of them: Go lowercases package
  -- directories (`Probe.CaseA`, `Probe.Casea`), and on macOS and Windows any
  -- two paths that differ only in case are one file.
  let mut seen : Std.HashMap String String := {}
  for (p, _) in files do
    if let some q := seen[p.toLower]? then
      let key (n : Name) : String := (String.ofList (n.toString.toList.filter Char.isAlphanum)).toLower
      let clash := mods.toList.filter fun m => mods.any fun m' => m'.name != m.name && key m'.name == key m.name
      let which := if clash.isEmpty then "two modules" else " and ".intercalate (clash.map (s!"`{·.name}`"))
      IO.eprintln s!"leanto: {which} would be written to one file ({if q == p then p else s!"{q}, {p}"}: paths equal up to letter case); rename one"
      return 1
    seen := seen.insert p.toLower p
  -- `.leanto-files` in `out` lists what the previous run wrote: files it
  -- listed that this run does not write are stale and removed. Files leanto
  -- did not write are never touched.
  let manifest := out / manifestName
  let old ← if ← manifest.pathExists then IO.FS.lines manifest else pure #[]
  let paths := files.map (·.1)
  for p in old do
    if p.isEmpty || paths.contains p || !safeRelative p then continue
    let file := out / p
    if ← file.pathExists then
      IO.FS.removeFile file
      IO.println s!"removed {file}"
  for (path, contents) in files do
    let file := out / path
    if let some dir := file.parent then IO.FS.createDirAll dir
    IO.FS.writeFile file contents
    IO.println s!"wrote {file}"
  IO.FS.writeFile manifest <| String.join <|
    (paths.qsort (· < ·)).toList.map (· ++ "\n")
  return 0
where
  manifestName := ".leanto-files"
  /-- A path inside `out`: relative, no `..` (the manifest is a file in the
  user's tree, so do not trust it to stay inside `out`). -/
  safeRelative (p : String) : Bool :=
    !p.startsWith "/" && !(p.splitOn "/").contains ".."

/-! ## `leanto check` and `leanto summary`: Specs ↔ Proofs (Leanto/Specs.lean) -/

/-- `Specs` names the module `Specs.lean` if it exists, plus every module in
the directory `Specs/`. -/
partial def expandModule (root : System.FilePath) (arg : String) : IO (Array Name) := do
  let base : System.FilePath := root / (arg.replace "." "/")
  let pre := root.toString ++ "/"
  let mut mods := #[]
  if ← (base.addExtension "lean").pathExists then mods := mods.push arg.toName
  if ← base.isDir then
    let files ← base.walkDir
    for f in files.qsort (·.toString < ·.toString) do
      if f.extension == some "lean" then
        let rel := (f.withExtension "").toString
        let rel := if rel.startsWith pre then (rel.drop pre.length).toString else rel
        mods := mods.push (rel.replace "/" ".").toName
  if mods.isEmpty then throw <| IO.userError s!"no module or directory {arg} in {root}"
  return mods

def specReport (args : List String) : IO (Option (Environment × Leanto.Specs.Report)) := do
  if args.isEmpty then IO.eprintln usage; return none
  -- the same project setup as `gen` (`--root`, toolchain check, search path)
  let root? ← rootRef.get
  let mods ← args.toArray.flatMapM (expandModule (root?.getD "."))
  let (sysroot, sp) ← Leanto.Host.setup root?
  initSearchPath sysroot sp
  let env ← importModules (mods.map ({ module := · })) {} (trustLevel := 1024) (loadExts := true)
  let r ← runCore env (Leanto.Specs.check mods.contains mods.contains)
  return some (env, r)

def checkSpecs (args : List String) : IO UInt32 := do
  let some (_, r) ← specReport args | return 2
  IO.print r.render
  return if r.ok then 0 else 1

def summary (args : List String) : IO UInt32 := do
  let some (env, r) ← specReport args | return 2
  IO.print (← runCore env (Leanto.Summary.render r).run')
  return 0

/-- `leanto gen` options, in any order, each at most once. -/
structure GenOptions where
  runtime : Option Leanto.Backend.Runtime.RuntimeMode := none
  tsImports : Option Leanto.Backend.TSImports.ImportStyle := none
  goModule : Option String := none
  noGoMod : Bool := false
  noCodecs : Bool := false

/-- Parse the options after `gen <Module> --to <lang> --out <dir>`:
`--runtime file|package` and `--no-codecs` for every language,
`--ts-imports ts|js|bare` and `--ts-runtime` (another name for `--runtime`)
for ts, `--module <path>` and `--no-go-mod` for go. -/
def genOptions (lang : String) : List String → GenOptions → Option GenOptions
  | [], o => some o
  | "--runtime" :: v :: rest, o => do
    if o.runtime.isSome then none
    genOptions lang rest { o with runtime := some (← Leanto.Backend.Runtime.RuntimeMode.ofString? v) }
  | "--ts-runtime" :: v :: rest, o => do
    if lang != "ts" || o.runtime.isSome then none
    genOptions lang rest { o with runtime := some (← Leanto.Backend.Runtime.RuntimeMode.ofString? v) }
  | "--ts-imports" :: v :: rest, o => do
    if lang != "ts" || o.tsImports.isSome then none
    genOptions lang rest { o with tsImports := some (← Leanto.Backend.TSImports.ImportStyle.ofString? v) }
  | "--module" :: path :: rest, o => do
    if lang != "go" || o.goModule.isSome then none
    genOptions lang rest { o with goModule := some path }
  | "--no-go-mod" :: rest, o =>
    if lang != "go" || o.noGoMod then none else genOptions lang rest { o with noGoMod := true }
  | "--no-codecs" :: rest, o => if o.noCodecs then none else genOptions lang rest { o with noCodecs := true }
  | _, _ => none

def run : List String → IO UInt32
  | ["list", mod] => do
    let env ← loadEnv mod.toName
    for n in Leanto.exportedDecls env do
      IO.println n
    return 0
  | "dump-lcnf" :: mod :: rest => dumpLcnf mod.toName rest
  | ["dump-ir", mod] => dumpIr mod.toName
  | "gen" :: mod :: "--to" :: lang :: "--out" :: out :: opts =>
    match ["ts", "rb", "py", "go", "java", "rs"].contains lang, genOptions lang opts {} with
    | true, some o =>
      gen mod.toName lang out (o.goModule.getD "leanto.gen") (o.tsImports.getD .ts)
        (o.runtime.getD .file) (!o.noCodecs) o.noGoMod
    | _, _ => do IO.eprintln usage; return 2
  | "check" :: rest => checkSpecs rest
  | "summary" :: rest => summary rest
  | _ => do
    IO.eprintln usage
    return 2

unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  match args with
  | ["--version"] =>
    IO.println s!"leanto {Leanto.Host.version} (Lean {Lean.versionString})"; return 0
  | "--root" :: dir :: rest => rootRef.set (some dir); run rest
  | _ => run args
