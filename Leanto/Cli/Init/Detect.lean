import Leanto.Cli.Init.HostFiles

/-! `leanto init`: CLI option parsing and host project/toolchain detection. -/
namespace Leanto.Cli.Scaffold
open LeantoFiles
open System Lean

/-! ## Options and detection -/

def hostProbes : List (String × String) :=
  [("package.json", "ts"), ("Gemfile", "rb"), ("pyproject.toml", "py"),
    ("setup.py", "py"), ("requirements.txt", "py"), ("go.mod", "go"), ("Cargo.toml", "rs"),
    ("pom.xml", "java"), ("build.gradle", "java"), ("build.gradle.kts", "java")]

def detect (host : FilePath) : IO (Option (String × String)) := do
  for (f, l) in hostProbes do
    if ← (host / f).pathExists then return some (l, f)
  return none

/-- Host-looking projects nested in `base`'s subfolders, `depth` levels down
(rel path from `rel`'s root, marker file): a directory with a marker is a
candidate and is not searched deeper. Hidden directories and node_modules
are skipped. Init never searches for its host: it names these so the user
can pass `--host`/`--dir` instead of init writing beside them. -/
partial def nestedBelow (base : FilePath) (rel : String) (depth : Nat) :
    IO (List (String × String)) := do
  if depth == 0 then return []
  let entries : Array IO.FS.DirEntry ← try pure (← base.readDir) catch _ => pure #[]
  let mut out : List (String × String) := []
  for e in entries do
    let name := e.path.fileName.getD ""
    if name.startsWith "." || name == "node_modules" then continue
    unless ← e.path.isDir do continue
    let rel' := if rel.isEmpty then name else rel ++ "/" ++ name
    let mut marker : Option String := none
    for (f, _) in hostProbes do
      if marker.isNone && (← (e.path / f).pathExists) then marker := some f
    match marker with
    | some f => out := out ++ [(rel', f)]
    | none => out := out ++ (← nestedBelow e.path rel' (depth - 1))
  return out

/-- The nested host candidates under `host`, sorted by path. -/
def nestedHosts (host : FilePath) : IO (List (String × String)) :=
  return (← nestedBelow host "" 2).mergeSort (fun a b => a.1 < b.1)

/-- The import style tsconfig.json's module resolution needs. -/
def tsImportsFor (host : FilePath) : IO String := do
  let some t ← readIfExists (host / "tsconfig.json") | return "ts"
  let t := String.ofList (t.toList.filter (fun ch => !ch.isWhitespace)) |>.toLower
  let has (s : String) := (t.splitOn s).length > 1
  if has "\"allowimportingtsextensions\":true" || has "\"rewriterelativeimportextensions\":true" then return "ts"
  if has "\"moduleresolution\":\"bundler\"" then return "bare"
  if has "nodenext" || has "node16" then return "js"
  return "bare"

def tomlString (text key : String) (sect : Option String := none) : Option String :=
  Leanto.Toml.stringVal text key sect

/-- Python: the package of a src layout (`src/<package>/__init__.py`):
pyproject.toml's project name if it is one, else the only one. -/
def pyPackage (host : FilePath) : IO (Option String) := do
  unless ← srcLayout host do return none
  let pkgs ← try
      (← (host / "src").readDir).filterM fun e => do
        return (← e.path.isDir) && (← (e.path / "__init__.py").pathExists)
    catch _ => pure #[]
  let names := (pkgs.map (·.fileName)).qsort (· < ·)
  let proj := (← readIfExists (host / "pyproject.toml")).bind fun t => tomlString t "name" "[project]"
  let norm (s : String) := (s.map fun ch => if ch == '-' || ch == '.' then '_' else ch).toLower
  if let some p := proj then
    if names.contains (norm p) then return some (norm p)
  return if names.size == 1 then names[0]? else none

/-- An XML element's text: the first `<tag>` outside `<parent>`. -/
def pomGroupId (pom : String) : Option String :=
  let strip (s open_ close : String) : String := match splitFirst s open_ with
    | some (a, b) => match splitFirst b close with | some (_, c) => a ++ c | none => s
    | none => s
  let own := strip pom "<parent>" "</parent>"
  let first (s : String) := (splitFirst s "<groupId>").bind fun (pre, b) =>
    -- before any nested section: the project's own
    if ["<dependencies>", "<build>", "<dependencyManagement>", "<profiles>", "<modules>"].any (contains pre)
    then none else (splitFirst b "</groupId>").map (·.1.trimAscii.toString)
  match first own with
  | some g => some g
  | none => (splitFirst pom "<parent>").bind fun (_, b) => first b

/-- A Java package name: dot-separated identifiers, none a keyword. -/
def javaPackageOk (p : String) : Bool :=
  let keywords := ["abstract", "assert", "boolean", "break", "byte", "case", "catch", "char", "class",
    "const", "continue", "default", "do", "double", "else", "enum", "extends", "final", "finally",
    "float", "for", "goto", "if", "implements", "import", "instanceof", "int", "interface", "long",
    "native", "new", "package", "private", "protected", "public", "return", "short", "static",
    "strictfp", "super", "switch", "synchronized", "this", "throw", "throws", "transient", "try",
    "void", "volatile", "while", "true", "false", "null", "_"]
  (p.splitOn ".").all fun c =>
    match c.toList with
    | h :: t => (h.isAlpha || h == '_') && t.all (fun ch => ch.isAlphanum || ch == '_') && !keywords.contains c
    | [] => false

/-- Java: the build's group (pom.xml's groupId, build.gradle's `group`). -/
def javaGroup (host : FilePath) : IO (Option String) := do
  if let some pom ← readIfExists (host / "pom.xml") then
    return (pomGroupId pom).filter javaPackageOk
  for f in ["build.gradle", "build.gradle.kts"] do
    if let some g ← readIfExists (host / f) then
      let v := (g.splitOn "\n").findSome? fun l =>
        let l := l.trimAscii.toString
        if l.startsWith "group" then
          match splitFirst l "=" with
          | some (k, v) => if k.trimAscii.toString == "group" then
              some (((v.trimAscii.toString.drop 1).takeWhile (fun ch => ch != '"' && ch != '\'')).toString)
            else none
          | none => none
        else none
      return v.filter javaPackageOk
  return none

def isModuleName (s : String) : Bool :=
  !s.isEmpty && s.front.isUpper && s.all (fun ch => ch.isAlphanum || ch == '_') &&
  !["Init", "Std", "Lean", "Lake", "Leanto", "Specs", "Proofs", "Main"].contains s

structure Opts where
  host : Option String := none
  specs : Option String := none
  proofs : Option String := none
  dir : Option String := none
  lang : Option String := none
  out : Option String := none
  name : Option String := none
  tsImports : Option String := none
  goModule : Option String := none
  javaPackage : Option String := none
  ref : String := s!"v{Leanto.Host.version}"
  path : Option String := none
  force : Bool := false
  build : Bool := false

def parse : Opts → List String → Except String Opts
  | o, [] => .ok o
  | o, "--host" :: v :: r => parse { o with host := some v } r
  | o, "--specs" :: v :: r => parse { o with specs := some v } r
  | o, "--proofs" :: v :: r => parse { o with proofs := some v } r
  | o, "--dir" :: v :: r => parse { o with dir := some v } r
  | o, "--lang" :: v :: r => match o.lang with
    | some w => if w == v then parse o r else
      .error s!"--lang {w} and --lang {v}: init sets a project up for one language. Give it the first, then add {v} in leanto.toml, to `targets` under [defaults] and its folder under [out] (docs/guide.md, \"The convention\")"
    | none => parse { o with lang := some v } r
  | o, "--out" :: v :: r => parse { o with out := some v } r
  | o, "--name" :: v :: r => parse { o with name := some v } r
  | o, "--ts-imports" :: v :: r => parse { o with tsImports := some v } r
  | o, "--go-module" :: v :: r => parse { o with goModule := some v } r
  | o, "--package" :: v :: r => parse { o with javaPackage := some v } r
  | o, "--ref" :: v :: r => parse { o with ref := v } r
  | o, "--leanto-path" :: v :: r => parse { o with path := some v } r
  | o, "--force" :: r => parse { o with force := true } r
  | o, "--build" :: r => parse { o with build := true } r
  -- the default since 0.8; kept so older scripts still run
  | o, "--no-build" :: r => parse { o with build := false } r
  -- init.sh's own option, passed through with the rest
  | o, "--yes" :: r => parse o r
  | o, "-y" :: r => parse o r
  | _, a :: _ => .error s!"unknown option {a}"

def hasLakefile (d : FilePath) : IO Bool := do
  return (← (d / "lakefile.toml").pathExists) || (← (d / "lakefile.lean").pathExists)

/-- A go.mod directive's argument: `<word> <arg> // comment`, quotes removed. -/
def goModArg (word : String) (text : String) : Option String :=
  (text.splitOn "\n").findSome? fun l =>
    let l := ((l.splitOn "//").headD "").trimAscii.toString
    if l.startsWith (word ++ " ") || l.startsWith (word ++ "\t") then
      let a := (l.drop word.length).trimAscii.toString
      let a := if a.startsWith "\"" && a.endsWith "\"" && a.length ≥ 2 then ((a.drop 1).dropEnd 1).toString else a
      if a.isEmpty then none else some a
    else none

/-- `1.21`, `1.21.3`, `1.21rc1` → (1, 21). -/
def goVersionPair (v : String) : Option (Nat × Nat) :=
  match v.splitOn "." with
  | ma :: mi :: _ => do
    let mi := (mi.takeWhile Char.isDigit).toString
    return (← ma.toNat?, ← mi.toNat?)
  | _ => none

/-- The Go settings: inside the host's module when it has a go.mod (the
packages' path is the module's path and `out`), unless `--go-module` names
a module of their own. -/
def configureGo (host : FilePath) (goModule : Option String) (name out : String) :
    IO (Except String (String × Bool × Option String)) := do
  if let some m := goModule then
    if m.isEmpty then return .error "--go-module: give a module path"
    return .ok (m, false, none)
  let some text ← readIfExists (host / "go.mod")
    | IO.println s!"leanto init: no go.mod in {host}: the generated code is a module of its own, {name.toLower} (--go-module chooses its path)"
      return .ok (name.toLower, false, none)
  let some modPath := goModArg "module" text
    | return .error s!"{host / "go.mod"} has no module line: fix it, or pass --go-module <path> for a module of its own"
  let comps := (out.splitOn "/").filter (fun s => !s.isEmpty && s != ".")
  if out.startsWith "/" || comps.contains ".." || comps.isEmpty then
    return .error s!"--out {out} is not inside go.mod's module ({host}): give a directory inside it, or pass --go-module <path> for a module of its own"
  let old := (goModArg "go" text).filter fun v =>
    match goVersionPair v, goVersionPair Leanto.Backend.Go.goVersion with
    | some a, some b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
    | _, _ => false
  return .ok (modPath ++ "/" ++ "/".intercalate comps, true, old)

/-- The lean_libs of a lakefile.toml: (name, glob roots). -/
def lakeLibsB (text : String) : List (String × List String) :=
  (text.splitOn "[[lean_lib]]").drop 1 |>.filterMap fun b =>
    let nm := tomlString b "name"
    -- the quoted strings on the globs line; each glob's root is before ".+"
    let quoted := ((b.splitOn "\n").find? (·.contains "globs =") |>.getD "").splitOn "\""
      |>.zipIdx.filterMap fun (tok, i) => if i % 2 == 1 then some tok else none
    let roots := quoted.map fun g => ((g.splitOn ".+").headD g)
    -- no `globs`: Lake roots the library at `roots`, or at its own name
    let explicit := ((b.splitOn "\n").find? (·.startsWith "roots =") |>.getD "").splitOn "\""
      |>.zipIdx.filterMap fun (tok, i) => if i % 2 == 1 then some tok else none
    nm.map fun n => (n, if !roots.isEmpty then roots else if !explicit.isEmpty then explicit else [n])

/-- Does `dir.lean`, or any .lean file directly in `dir`, contain `needle`? -/
def dirHasB (dir : FilePath) (needle : String) : IO Bool := do
  if let some t ← readIfExists (dir.addExtension "lean") then
    if t.contains needle then return true
  try
    let es ← dir.readDir
    let mut found := false
    for e in es do
      if e.path.extension == some "lean" && !found then
        let text ← IO.FS.readFile e.path
        if text.contains needle then found := true
    return found
  catch _ => return false

/-- Detect (specsLib, specsDir, proofsLib, proofsDir) from the host's
lakefile + a contents scan, overridden by `--specs`/`--proofs`. -/
def detectSpecLibsB (host : FilePath) (dir : String) (specsOpt proofsOpt : Option String) :
    IO (String × String × String × String) := do
  let text ← (readIfExists (host / dir / "lakefile.toml")).map (·.getD "")
  -- a library counts only if its sources exist: a `Specs`/`Proofs`
  -- table an earlier init wrote before detection found the real ones
  -- must not win over them
  let exists_ (r : String) : IO Bool := do
    pure ((← (host / dir / r).isDir) || (← (host / dir / (r ++ ".lean")).pathExists))
  let mut libs : List (String × List String) := []
  for (nm, roots) in lakeLibsB text do
    if ← roots.anyM exists_ then libs := libs ++ [(nm, roots)]
  let byName (n : String) : Option (String × String) :=
    (libs.find? (·.1 == n)).map fun (nm, roots) => (nm, roots.headD nm)
  -- `RwSpec`, `AppSpecs`, `spec`: a name or root ending in spec(s) or proof(s)
  let rootHas (needle : String) (l : String × List String) : Bool :=
    (l.1 :: l.2).any fun r => let r := r.toLower; r.endsWith needle || r.endsWith (needle ++ "s")
  let mut specs : Option (String × String) :=
    match specsOpt with
    | some n => byName n |>.or (some (n, n))
    | none => byName "Specs" |>.or ((libs.find? (rootHas "spec")).map fun (nm, roots) => (nm, roots.headD nm))
  if specs.isNone then
    for (nm, roots) in libs do
      for r in roots do
        if nm != "Leanto" && (← dirHasB (host / dir / r) ".Spec") then
          specs := some (nm, r)
          break
  let mut proofs : Option (String × String) :=
    match proofsOpt with
    | some n => byName n |>.or (some (n, n))
    | none => byName "Proofs" |>.or ((libs.find? (rootHas "proof")).map fun (nm, roots) => (nm, roots.headD nm))
  if proofs.isNone then
    for (nm, roots) in libs do
      for r in roots do
        if nm != "Leanto" && (← dirHasB (host / dir / r) (match specs with | some (s, _) => s!"import {s}" | none => "import Specs")) then
          proofs := some (nm, r)
          break
  let (sl, sd) := specs.getD ("Specs", "Specs")
  let (pl, pd) := proofs.getD ("Proofs", "Proofs")
  return (sl, sd, pl, pd)

/-- Any `.lean` file under `d` (outside `.lake`): an existing Lean project. -/
partial def anyLeanDeep (d : FilePath) : IO Bool := do
  let entries ← try pure (← d.readDir) catch _ => pure #[]
  for e in entries do
    let name := e.path.fileName.getD ""
    if name == ".lake" then continue
    if ← e.path.isDir then
      if ← anyLeanDeep e.path then return true
    else if e.path.extension == some "lean" then return true
  return false

/-- Resolve the options against the file system and what earlier runs
remembered (an option given now wins). -/

def configure (o : Opts) : IO (Except String Config) := do
  let cwd ← IO.currentDir
  let inLake ← hasLakefile cwd
  if inLake && o.host.isNone then
    let lf ← readIfExists (cwd / "lakefile.toml")
    if (lf.getD "").startsWith "name = \"leanto\"" || ((lf.getD "").splitOn "\nname = \"leanto\"\nversion").length > 1 then
      return .error "this is leanto's own repository: pass --host <your project>"
  let host : FilePath := match o.host with
    | some h => h
    | none => if inLake then cwd.parent.getD cwd else cwd
  let host ← IO.FS.realPath host
  let dir : String := match o.dir with
    | some d => d
    | none => if inLake then (cwd.fileName.getD "logic") else "logic"
  if dir.startsWith "/" || (dir.splitOn "/").contains ".." then
    return .error s!"--dir {dir}: give a directory inside the host project, relative to it"
  -- what the previous runs were given
  let memory ← match ← readIfExists (host / dir / stateFile) with
    | some t => match Json.parse t with
      | .ok j => pure (Memory.ofJson j)
      | .error e => return .error s!"{dir}/{stateFile}: not JSON ({e}): fix or delete it"
    | none => pure {}
  -- The host project may be nested (its package.json in a subfolder), in
  -- which case the host init finds today -- the current directory, or the
  -- parent of a Lake-project current directory -- is the repository root,
  -- and the default `dir` would write beside the nested project, not
  -- inside it. Init does not search subfolders for its host (there may be
  -- several, and picking one silently could wire the wrong project), so
  -- refuse and name the candidates. A previous init's state file at
  -- host/dir exempts a rerun; an explicit --dir is the user's choice.
  if o.dir.isNone && !(← (host / dir / stateFile).pathExists) && (← detect host).isNone then
    let head := (dir.splitOn "/").headD dir
    let nested ← (nestedHosts host).map (·.filter (·.1 != head))
    unless nested.isEmpty do
      let first := (nested.headD ("<dir>", "")).1
      let names := ", ".intercalate (nested.map fun (rel, f) => s!"{rel} ({f})")
      return Except.error (s!"no host project in {host} (no package.json, Gemfile, pyproject.toml, " ++
        s!"go.mod, Cargo.toml, pom.xml or build.gradle there), but host-looking projects " ++
        s!"are nested in it: {names}. Without --dir, init would write {dir}/ in {host}, beside " ++
        s!"them, not inside one. Pass --host {host}/{first} so {dir} goes inside it, " ++
        s!"or pass --dir {first}/{dir} if {host} really is the host.")
  let given : List (String × Option String) :=
    [("lang", o.lang), ("out", o.out), ("name", o.name), ("ts-imports", o.tsImports),
     ("go-module", o.goModule), ("package", o.javaPackage), ("specs", o.specs), ("proofs", o.proofs)]
  let options := given.foldl (fun acc (k, v) => match v with
    | some v => (acc.filter (·.1 != k)).push (k, v)
    | none => acc) memory.options
  let opt (k : String) : Option String := Memory.get options k
  let lang? ← match opt "lang" with
    | some l => pure (some l)
    | none => do
      match ← detect host with
      | some (l, f) =>
        IO.println s!"leanto init: {langName l} project ({f} in {host}); --lang chooses another"
        pure (some l)
      | none => pure none
  let some lang := lang?
    | return .error s!"no package.json, Gemfile, pyproject.toml, go.mod, Cargo.toml, pom.xml or build.gradle in {host}: pass --lang ts|rb|py|go|rs|java"
  unless ["ts", "rb", "py", "go", "rs", "java"].contains lang do
    return .error s!"--lang {lang}: one of ts, rb, py, go, rs, java"
  let name := (opt "name").getD "Logic"
  unless isModuleName name do
    return .error s!"--name {name}: a capitalised Lean module name (letters, digits, _), not one of Lean's or leanto's own"
  if lang == "rb" && Leanto.Backend.Ruby.rubyCoreConsts.contains name then
    return .error s!"--name {name}: Ruby already has a constant of this name, and leanto gen --to rb refuses it; choose another"
  let tsImports ← match opt "ts-imports" with
    | some s => pure s
    | none => if lang == "ts" then tsImportsFor host else pure "ts"
  unless ["ts", "js", "bare"].contains tsImports do
    return .error s!"--ts-imports {tsImports}: one of ts, js, bare"
  if o.goModule.isSome && lang != "go" then
    return .error "--go-module is for Go hosts (--lang go)"
  if o.javaPackage.isSome && lang != "java" then
    return .error "--package is for Java hosts (--lang java)"
  let defOut ← if lang == "py" then
      pure <| match ← pyPackage host with
        | some p => s!"src/{p}/logic_gen"
        | none => defaultOut lang
    else pure (defaultOut lang)
  let out := (((opt "out").getD defOut).dropEndWhile (· == '/')).toString
  let (goModule, goInHost, goOld) ← if lang != "go" then pure ("", false, none) else
    match ← configureGo host (opt "go-module") name out with
    | .ok r => pure r
    | .error e => return .error e
  let javaPackage ← if lang != "java" then pure "" else
    match opt "package" with
    | some p => pure p
    | none => pure ((← javaGroup host).getD "")
  if lang == "java" && !javaPackage.isEmpty && !javaPackageOk javaPackage then
    return .error s!"--package {javaPackage}: a Java package name (com.acme.billing)"
  let url := (← IO.getEnv "LEANTO_GIT_URL").getD gitUrl
  let source ← match o.path with
    | some p => do
      -- relative to the lakefile's directory: Lake resolves it there, so the
      -- lakefile is not tied to this machine's layout. (Every path on one
      -- root is expressible; an absolute `path =` only comes from a lakefile
      -- written before this, and `main` warns about it.)
      let base := cwd.toString
      let lakefileDir ← absolutePath base (host.toString ++ "/" ++ dir)
      pure (.path (relativePath lakefileDir (← absolutePath base p)))
    | none => do
      -- a new lakefile only: an existing one keeps its require
      if ← (host / dir / "lakefile.toml").pathExists then pure (.git url o.ref) else
      match ← branchCommit url o.ref with
      | some sha => pure (.git url sha (some o.ref))
      | none => pure (.git url o.ref)
  let (specsLib, specsDir, proofsLib, proofsDir) ←
    detectSpecLibsB host dir (opt "specs") (opt "proofs")
  -- a new project (no Lean sources yet, or leanto.toml already there) gets
  -- the model convention; an existing 0.7-style project keeps its layout
  -- and its scripts (plain gen keeps working there)
  let convention := (← (host / dir / "leanto.toml").pathExists) ||
    (← (host / dir / name / "Api.lean").pathExists) ||
    !(← anyLeanDeep (host / dir))
  return .ok {
    host, dir, lang, name, tsImports, force := o.force, build := o.build, out, convention
    goModule, goInHost, goOld, javaPackage, specsLib, specsDir, proofsLib, proofsDir, source, memory, options }


end Leanto.Cli.Scaffold
