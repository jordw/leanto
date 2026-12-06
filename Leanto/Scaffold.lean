import Lean.Data.Json
import Leanto.Host
import Leanto.Backend.Ruby
import Leanto.Backend.Go

/-!
# `leanto init`: scaffold a Lean project for leanto in a host repository

Writes, into the host project (default: the current directory, or the
parent of the current directory when that is a Lake project):

- `<dir>/` (default `logic/`): `lean-toolchain`, `lakefile.toml` requiring
  leanto (created, or completed with the libraries when `init.sh` or the
  user wrote only the `[[require]]`), `.gitignore`, a root module with an
  example, `Specs/<Name>.lean` and `Proofs/<Name>.lean`;
- the host wiring: `package.json` scripts (TypeScript; and a
  `tsconfig.json` if there is none) or `bin/logic` (other languages), `.gitattributes` marking the output generated, a CI
  workflow, and a block for coding agents in `AGENTS.md` and `CLAUDE.md`;

then builds the project, generates the code, runs `leanto check` and
prints what to do next. The templates are in `templates/` (embedded here,
so the release binary carries them).

Idempotent: a file that exists with the content `init` would write is left
as it is; one that differs is kept and reported, unless `--force`. Text
added to a host file (`package.json`, `.gitattributes`, the agents block
between its markers) is added once.
-/

namespace Leanto.Scaffold
open System Lean

def usage : String :=
  "usage: leanto init [options]      set up a Lean project for leanto in a host repository
  --lang ts|rb|py|go|rs|java   the host's language (default: detected from package.json,
                               Gemfile, pyproject.toml, go.mod, Cargo.toml, pom.xml/build.gradle)
  --dir <dir>                  the Lean project, relative to the host (default: logic)
  --out <dir>                  where generated code goes, relative to the host
                               (default: src/logic, lib/logic, logic_gen, gen/logic, src/main/java)
  --name <Name>                the root Lean module (default: Logic)
  --ts-imports ts|js|bare      TypeScript import style (default: from tsconfig.json)
  --go-module <path>           Go: generate a module of its own with this path (and a go.mod
                               in --out) instead of packages of the host's module (default
                               when go.mod is found: <its module path>/<out>, no go.mod)
  --host <dir>                 the host project (default: the current directory, or its
                               parent when the current directory is a Lake project)
  --ref <tag|commit>           the leanto version a new lakefile.toml requires (default: v" ++
    Leanto.Host.version ++ ")
  --leanto-path <dir>          require leanto from a local checkout instead
  --no-build                   do not build, generate and check afterwards
  --force                      replace files that differ from what init would write
Run again at any time: it adds what is missing and leaves the rest alone."

/-! ## Templates -/

def tLibs : String := include_str "../templates/lakefile-libs.toml"
def tGitignore : String := include_str "../templates/gitignore"
def tRoot : String := include_str "../templates/Root.lean"
def tSpecs : String := include_str "../templates/Specs.lean"
def tProofs : String := include_str "../templates/Proofs.lean"
def tWorkflow : String := include_str "../templates/logic.yml"
def tBinLogic : String := include_str "../templates/bin-logic"
def tAgents : String := include_str "../templates/agents.md"
def tTsconfig : String := include_str "../templates/tsconfig.json"

def beginMarker : String := "<!-- leanto:begin (written by leanto init; it replaces this block only with --force) -->"
def endMarker : String := "<!-- leanto:end -->"

/-- The `[[require]]` header of a new `lakefile.toml`. `init.sh` writes the
same text (tests/init/run.sh checks they agree). -/
def lakefileHeader (pkg : String) (source : Sum String String) : String :=
  let src := match source with
    | .inl path => s!"path = \"{path}\""
    | .inr ref => s!"git = \"https://github.com/jordw/leanto.git\"\nrev = \"{ref}\""
  s!"name = \"{pkg}\"\n\n[[require]]\nname = \"leanto\"\n{src}\n"

/-! ## Configuration -/

structure Config where
  host : FilePath
  /-- The Lean project, relative to `host`. -/
  dir : String
  lang : String
  out : String
  name : String
  tsImports : String
  /-- Go: the generated packages' module path (`leanto gen --module`). -/
  goModule : String := ""
  /-- Go: the packages join the host's module (`--no-go-mod`), rather than
  being a module of their own. -/
  goInHost : Bool := false
  /-- Go: the host go.mod's `go` version, when older than generated code needs. -/
  goOld : Option String := none
  source : Sum String String
  force : Bool
  build : Bool

def langName : String → String
  | "ts" => "TypeScript" | "rb" => "Ruby" | "py" => "Python"
  | "go" => "Go" | "rs" => "Rust" | "java" => "Java" | l => l

def defaultOut : String → String
  | "ts" => "src/logic" | "rb" => "lib/logic" | "py" => "logic_gen"
  | "java" => "src/main/java" | _ => "gen/logic"

/-- `out` as seen from `dir` (both relative to the host). -/
def Config.outFromDir (c : Config) : String :=
  if c.out.startsWith "/" then c.out
  else
    let depth := (c.dir.splitOn "/").filter (fun s => !s.isEmpty && s != ".") |>.length
    String.join (List.replicate depth "../") ++ c.out

def shQuote (s : String) : String :=
  if s.toList.all (fun (ch : Char) => ch.isAlphanum || "/._-+:=@".toList.contains ch) && !s.isEmpty then s
  else "'" ++ s.replace "'" "'\\''" ++ "'"

def Config.genOpts (c : Config) : String :=
  if c.lang == "ts" && c.tsImports != "ts" then s!" --ts-imports {c.tsImports}"
  else if c.lang == "go" then s!" --module {shQuote c.goModule}{if c.goInHost then " --no-go-mod" else ""}"
  else ""

/-- The commands, run from the host's root. Elan's bin directory goes last
on PATH: `lake` is found right after init.sh installed elan, before a new
shell has read ~/.profile, and a `lake` already on PATH still wins. -/
def lakePath : String := "PATH=$PATH:$HOME/.elan/bin && "
def Config.genScript (c : Config) : String :=
  s!"{lakePath}cd {shQuote c.dir} && lake build && lake exe leanto gen {c.name} --to {c.lang} --out {shQuote c.outFromDir}{c.genOpts}"
def Config.checkScript (c : Config) : String :=
  s!"{lakePath}cd {shQuote c.dir} && lake build && lake exe leanto check Specs Proofs"
/-- What the user types. -/
def Config.gen (c : Config) : String :=
  if c.lang == "ts" then "npm run logic:gen" else "bin/logic gen"
def Config.check (c : Config) : String :=
  if c.lang == "ts" then "npm run logic:check" else "bin/logic check"

def natType : String → String
  | "ts" => "`bigint`" | "rb" => "`Integer`" | "py" => "`int`"
  | "java" => "`BigInteger`" | "go" => "`rt.Nat`" | "rs" => "`Nat` (its runtime's big integer)"
  | _ => "a big integer"

def nat53Type : String → String
  | "ts" => "`number`" | "rb" => "`Integer`" | "py" => "`int`"
  | "java" => "`long`" | "go" => "`uint64`" | "rs" => "`u64`"
  | _ => "a 64-bit integer"

def langNotes : String → String
  | "ts" => "`Nat` and `Int` are `bigint` (convert at the boundary with the runtime's helpers, `rt.nat(n)`); declare ids, counts and timestamps `Leanto.Nat53`/`Int53` instead and they are plain `number`s. Structures are readonly interfaces, `Option` is `T | null`. https://github.com/jordw/leanto/blob/main/docs/typescript.md"
  | "rb" => "structures are `Data` objects with snake_case fields, functions are module functions (`Logic.subtotal(items)`)."
  | "py" => "structures are frozen dataclasses with snake_case fields, lists are tuples."
  | _ => "structures are plain records or structs; `Nat` and `Int` are big integers; declare ids, counts and timestamps `Leanto.Nat53`/`Int53` and they are plain 64-bit integers."

/-- Go: the import path of the root module's package. -/
def Config.goImport (c : Config) : String :=
  s!"{c.goModule}/{Leanto.Backend.Go.pkgDir c.name.toName}"

def Config.notes (c : Config) : String :=
  let n := (langNotes c.lang).replace "Logic." (c.name ++ ".")
  if c.lang == "go" then
    n ++ s!" Import `\"{c.goImport}\"` (the runtime: `\"{c.goModule}/rt\"`)." ++
      (if c.goInHost then s!" The packages are part of this module, so `go build ./...`, `go vet ./...` and `go test ./...` cover them." else "")
  else n

def Config.vars (c : Config) : List (String × String) :=
  [("name", c.name), ("dir", c.dir), ("out", c.out), ("lang", c.lang),
   ("lang_name", langName c.lang), ("gen", c.gen), ("check", c.check),
   ("out_from_dir", c.outFromDir), ("gen_opts", c.genOpts),
   ("nat_type", natType c.lang), ("nat53_type", nat53Type c.lang),
   ("lang_notes", c.notes)]

def Config.render (c : Config) (t : String) : String :=
  c.vars.foldl (fun s (k, v) => s.replace ("{{" ++ k ++ "}}") v) t

/-! ## Writing files, idempotently -/

structure Report where
  lines : Array String := #[]
  kept : Nat := 0

abbrev M := StateT Report IO

def note (status : String) (path : String) : M Unit :=
  modify fun r => { r with lines := r.lines.push s!"  {status.pushn ' ' (10 - status.length)}{path}" }

def keep (path : String) (why : String) : M Unit := do
  note "kept" s!"{path} ({why}; --force replaces it)"
  modify fun r => { r with kept := r.kept + 1 }

def readIfExists (p : FilePath) : IO (Option String) := do
  if ← p.pathExists then return some (← IO.FS.readFile p) else return none

/-- Write `contents` to `host/rel` unless it holds something else already. -/
def place (c : Config) (rel : String) (contents : String) (exec := false) : M Unit := do
  let p := c.host / rel
  match ← readIfExists p with
  | some old =>
    if old == contents then note "unchanged" rel
    else if c.force then IO.FS.writeFile p contents; note "replaced" rel
    else keep rel "it differs from what init writes"
  | none =>
    if let some d := p.parent then IO.FS.createDirAll d
    IO.FS.writeFile p contents
    note "created" rel
  if exec then
    let _ ← IO.Process.output { cmd := "chmod", args := #["+x", p.toString] }

/-- The text before the first `needle`, and the text after it. -/
def splitFirst (s needle : String) : Option (String × String) :=
  match s.splitOn needle with
  | before :: rest@(_ :: _) => some (before, needle.intercalate rest)
  | _ => none

/-! ## lakefile.toml -/

def libNames (c : Config) : String := s!"[\"{c.name}\", \"Specs\", \"Proofs\"]"

/-- Create `lakefile.toml`, or complete one that requires leanto but has
no libraries yet (as `init.sh` writes it). -/
def lakefile (c : Config) : M Unit := do
  let rel := c.dir ++ "/lakefile.toml"
  let p := c.host / rel
  if ← (c.host / c.dir / "lakefile.lean").pathExists then
    if !(← p.pathExists) then
      note "skipped" s!"{c.dir}/lakefile.lean (a Lean lakefile: add lean_lib {c.name}, Specs (globs Specs.+) and Proofs (globs Proofs.+) yourself)"
      return
  let pkg := String.map (fun (ch : Char) => if ch.isAlphanum then ch else '_')
    ((FilePath.mk c.dir).fileName.getD "logic")
  let created := !(← p.pathExists)
  let old ← if created then pure (lakefileHeader pkg c.source) else IO.FS.readFile p
  if !(old.splitOn "name = \"leanto\"").length > 1 then
    keep rel "it does not require leanto"; return
  if (old.splitOn s!"[[lean_lib]]\nname = \"{c.name}\"").length > 1 then
    note "unchanged" rel; return
  -- complete it: default targets (top-level, so after the `name = ` line)
  -- and the libraries (appended)
  let lines := old.splitOn "\n"
  -- after the package's own `name = ` (the first one: the others are in tables)
  let lines := if lines.any (·.startsWith "defaultTargets") then lines
    else match lines.findIdx? (·.startsWith "name = ") with
      | some i => lines.take (i + 1) ++ [s!"defaultTargets = {libNames c}"] ++ lines.drop (i + 1)
      | none => s!"defaultTargets = {libNames c}" :: lines
  let new := "\n".intercalate lines ++ c.render tLibs
  if let some d := p.parent then IO.FS.createDirAll d
  IO.FS.writeFile p new
  note (if created then "created" else "completed") rel

/-! ## Host files -/

/-- Add `"logic:gen"` and `"logic:check"` to package.json's scripts,
textually (the rest of the file keeps its formatting), then check the
result parses and holds them. -/
def packageJson (c : Config) : M Unit := do
  let rel := "package.json"
  let p := c.host / rel
  let some text ← readIfExists p
    | note "skipped" s!"{rel} (none; run `{c.genScript}` to regenerate)"; return
  let wanted := [("logic:gen", c.genScript), ("logic:check", c.checkScript)]
  let .ok json := Json.parse text | keep rel "it is not valid JSON"; return
  let scripts := (json.getObjVal? "scripts").toOption
  let current k := scripts.bind fun s => (s.getObjValAs? String k).toOption
  let mut text := text
  let mut missing := #[]
  for (k, v) in wanted do
    match current k with
    | some old =>
      if old == v then continue
      if !c.force then keep s!"{rel} script {k}" "it runs something else"; continue
      -- the first occurrence of the old value after the key
      let some (pre, post) := splitFirst text s!"\"{k}\"" | continue
      let some (mid, rest) := splitFirst post (Json.str old).compress | continue
      text := pre ++ s!"\"{k}\"" ++ mid ++ (Json.str v).compress ++ rest
    | none => missing := missing.push (k, v)
  if !missing.isEmpty then
    -- indentation: that of the file's second line
    let ind := ((text.splitOn "\n").getD 1 "").takeWhile (fun ch => ch == ' ' || ch == '\t') |>.toString
    let ind := if ind.isEmpty then "  " else ind
    let entries (pad : String) := ",\n".intercalate
      (missing.toList.map fun (k, v) => pad ++ (Json.str k).compress ++ ": " ++ (Json.str v).compress)
    if scripts.isSome then
      let some (pre, post) := splitFirst text "\"scripts\"" | keep rel "no scripts object found"; return
      let some (colon, body) := splitFirst post "{" | keep rel "no scripts object found"; return
      let empty := body.trimAsciiStart.toString.startsWith "}"
      text := pre ++ "\"scripts\"" ++ colon ++ "{\n" ++ entries (ind ++ ind) ++
        (if empty then "\n" ++ ind ++ body.trimAsciiStart.toString else ",\n" ++ ind ++ ind ++ body.trimAsciiStart.toString)
    else
      -- a new "scripts" object goes last: before the final `}`
      let parts := text.splitOn "}"
      if parts.length < 2 then keep rel "it is not a JSON object"; return
      let body := ("}".intercalate parts.dropLast).trimAsciiEnd.toString
      let empty := body.endsWith "{"
      text := body ++ (if empty then "" else ",") ++ "\n" ++ ind ++ "\"scripts\": {\n" ++
        entries (ind ++ ind) ++ "\n" ++ ind ++ "}\n}" ++ parts.getLast!
  if text == (← IO.FS.readFile p) then note "unchanged" s!"{rel} (scripts logic:gen, logic:check)"; return
  -- the edit must leave valid JSON with exactly the scripts we meant
  let ok := match Json.parse text with
    | .ok j => wanted.all fun (k, v) =>
        let got := ((j.getObjVal? "scripts").toOption.bind fun s => (s.getObjValAs? String k).toOption)
        got == some v || (got.isSome && !c.force)
    | .error _ => false
  if !ok then
    keep rel s!"could not edit it safely: add the scripts yourself: \"logic:gen\": {(Json.str c.genScript).compress}"; return
  IO.FS.writeFile p text
  note "updated" s!"{rel} (scripts logic:gen, logic:check)"

/-- Append `line` to `host/rel` unless a line equal to it is there. -/
def appendLine (c : Config) (rel line : String) : M Unit := do
  let p := c.host / rel
  let old := (← readIfExists p).getD ""
  if (old.splitOn "\n").contains line then note "unchanged" rel; return
  let sep := if old.isEmpty || old.endsWith "\n" then "" else "\n"
  IO.FS.writeFile p (old ++ sep ++ line ++ "\n")
  note (if old.isEmpty then "created" else "updated") s!"{rel} ({line})"

/-- The agents block, between markers, in `host/rel`. -/
def agentsBlock (c : Config) (rel : String) : M Unit := do
  let block := beginMarker ++ "\n" ++ c.render tAgents ++ endMarker ++ "\n"
  let p := c.host / rel
  match ← readIfExists p with
  | none => IO.FS.writeFile p block; note "created" rel
  | some old =>
    match splitFirst old beginMarker with
    | none =>
      let sep := if old.isEmpty then "" else if old.endsWith "\n\n" then "" else if old.endsWith "\n" then "\n" else "\n\n"
      IO.FS.writeFile p (old ++ sep ++ block); note "updated" s!"{rel} (leanto block appended)"
    | some (pre, post) =>
      let rest := match splitFirst post endMarker with
        | some (_, r) => if r.startsWith "\n" then (r.drop 1).toString else r
        | none => ""
      let new := pre ++ block ++ rest
      if new == old then note "unchanged" s!"{rel} (leanto block)"
      else if c.force then IO.FS.writeFile p new; note "replaced" s!"{rel} (leanto block)"
      else keep s!"{rel} (leanto block)" "it differs from what init writes"

/-! ## Options and detection -/

def detect (host : FilePath) : IO (Option (String × String)) := do
  let probes := [("package.json", "ts"), ("Gemfile", "rb"), ("pyproject.toml", "py"),
    ("setup.py", "py"), ("requirements.txt", "py"), ("go.mod", "go"), ("Cargo.toml", "rs"),
    ("pom.xml", "java"), ("build.gradle", "java"), ("build.gradle.kts", "java")]
  for (f, l) in probes do
    if ← (host / f).pathExists then return some (l, f)
  return none

/-- The import style tsconfig.json's module resolution needs. -/
def tsImportsFor (host : FilePath) : IO String := do
  let some t ← readIfExists (host / "tsconfig.json") | return "ts"
  let t := String.ofList (t.toList.filter (fun ch => !ch.isWhitespace)) |>.toLower
  let has (s : String) := (t.splitOn s).length > 1
  if has "\"allowimportingtsextensions\":true" || has "\"rewriterelativeimportextensions\":true" then return "ts"
  if has "\"moduleresolution\":\"bundler\"" then return "bare"
  if has "nodenext" || has "node16" then return "js"
  return "bare"

def isModuleName (s : String) : Bool :=
  !s.isEmpty && s.front.isUpper && s.all (fun ch => ch.isAlphanum || ch == '_') &&
  !["Init", "Std", "Lean", "Lake", "Leanto", "Specs", "Proofs", "Main"].contains s

structure Opts where
  host : Option String := none
  dir : Option String := none
  lang : Option String := none
  out : Option String := none
  name : String := "Logic"
  tsImports : Option String := none
  goModule : Option String := none
  ref : String := s!"v{Leanto.Host.version}"
  path : Option String := none
  force : Bool := false
  build : Bool := true

def parse : Opts → List String → Except String Opts
  | o, [] => .ok o
  | o, "--host" :: v :: r => parse { o with host := some v } r
  | o, "--dir" :: v :: r => parse { o with dir := some v } r
  | o, "--lang" :: v :: r => parse { o with lang := some v } r
  | o, "--out" :: v :: r => parse { o with out := some v } r
  | o, "--name" :: v :: r => parse { o with name := v } r
  | o, "--ts-imports" :: v :: r => parse { o with tsImports := some v } r
  | o, "--go-module" :: v :: r => parse { o with goModule := some v } r
  | o, "--ref" :: v :: r => parse { o with ref := v } r
  | o, "--leanto-path" :: v :: r => parse { o with path := some v } r
  | o, "--force" :: r => parse { o with force := true } r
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
def configureGo (host : FilePath) (o : Opts) (name out : String) :
    IO (Except String (String × Bool × Option String)) := do
  if let some m := o.goModule then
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

/-- Resolve the options against the file system. -/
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
  let dir := match o.dir with
    | some d => d
    | none => if inLake then (cwd.fileName.getD "logic") else "logic"
  if dir.startsWith "/" || (dir.splitOn "/").contains ".." then
    return .error s!"--dir {dir}: give a directory inside the host project, relative to it"
  let lang? ← match o.lang with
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
  unless isModuleName o.name do
    return .error s!"--name {o.name}: a capitalised Lean module name (letters, digits, _), not one of Lean's or leanto's own"
  if lang == "rb" && Leanto.Backend.Ruby.rubyCoreConsts.contains o.name then
    return .error s!"--name {o.name}: Ruby already has a constant of this name, and leanto gen --to rb refuses it; choose another"
  let tsImports ← match o.tsImports with
    | some s => pure s
    | none => if lang == "ts" then tsImportsFor host else pure "ts"
  unless ["ts", "js", "bare"].contains tsImports do
    return .error s!"--ts-imports {tsImports}: one of ts, js, bare"
  if o.goModule.isSome && lang != "go" then
    return .error "--go-module is for Go hosts (--lang go)"
  let out := ((o.out.getD (defaultOut lang)).dropEndWhile (· == '/')).toString
  let (goModule, goInHost, goOld) ← if lang != "go" then pure ("", false, none) else
    match ← configureGo host o o.name out with
    | .ok r => pure r
    | .error e => return .error e
  return .ok {
    host, dir, lang, name := o.name, tsImports, force := o.force, build := o.build, out
    goModule, goInHost, goOld
    source := match o.path with | some p => .inl p | none => .inr o.ref }

/-! ## Running it -/

def runSh (c : Config) (title script : String) : IO Bool := do
  IO.println s!"\n== {title}: {script}"
  -- the nested `lake` must not inherit this process's Lake environment
  let unset : Array (String × Option String) :=
    #["LAKE", "LAKE_HOME", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_AR", "LEAN_CC",
      "LAKE_PKG_URL_MAP", "DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH"].map (·, none)
  let child ← IO.Process.spawn
    { cmd := "sh", args := #["-c", script], cwd := some c.host, env := unset }
  return (← child.wait) == 0

def nextSteps (c : Config) (built : Bool) : String :=
  let d := c.dir
  let use := match c.lang with
    | "ts" =>
      let file := s!"{c.out}/{c.name}{if c.tsImports == "bare" then "" else "." ++ c.tsImports}"
      -- the specifier is relative to the importing file, not the host's root
      let eg := if c.out.startsWith "src/" then s!" (from src/index.ts: \"./{(c.out.drop 4).toString}/{c.name}{if c.tsImports == "bare" then "" else "." ++ c.tsImports}\")" else ""
      s!"import \{ subtotal, discounted, type LineItem } from the path from your file to {file}{eg}; Nat is bigint, Nat53 a number"
    | "rb" => s!"require_relative \"{c.out}/{c.name.toLower}\"; {c.name}.subtotal([...])"
    | "py" => s!"from {c.out.replace "/" "."}.{c.name.toLower} import subtotal, discounted"
    | "go" =>
      if c.goInHost then
        s!"import \"{c.goImport}\" (the runtime: \"{c.goModule}/rt\"); the packages in {c.out}/ are part of your module, so `go build ./...` and `go vet ./...` cover them"
      else
        s!"module {c.goModule} in {c.out}/: `go mod edit -require={c.goModule}@v0.0.0 -replace={c.goModule}=./{c.out}` in your module, then import \"{c.goImport}\""
    | "rs" => s!"the crate in {c.out}/ (add it as a path dependency in Cargo.toml)"
    | _ => s!"the package {c.name.toLower} in {c.out}/"
  "\nNext:\n" ++
  (match c.goOld with
    | some v => s!"  - go.mod says go {v}, and the generated code needs go {Leanto.Backend.Go.goVersion} or later: run `go mod edit -go={Leanto.Backend.Go.goVersion}`.\n"
    | none => "") ++
  (if built then "" else s!"  - Build and generate: {c.gen}\n") ++
  s!"  - Use the generated code: {use}\n" ++
  s!"  - Edit {d}/{c.name}.lean, then `{c.gen}` regenerates {c.out}/. Never edit {c.out}/ by hand.\n" ++
  s!"  - State what must hold in {d}/Specs/{c.name}.lean, prove it in {d}/Proofs/{c.name}.lean; `{c.check}` checks.\n" ++
  s!"  - In VS Code, install the \"Lean 4\" extension and open {d}/ to see errors and proof goals as you type.\n" ++
  s!"  - Commit {d}/ (lake-manifest.json too), {c.out}/, .gitattributes, .github/workflows/logic.yml,\n" ++
  s!"    AGENTS.md and CLAUDE.md{if c.lang == "ts" then ", package.json" else ", bin/logic"}. Coding agents read the leanto block in AGENTS.md/CLAUDE.md.\n" ++
  "  - Guide: https://github.com/jordw/leanto/blob/main/docs/guide.md\n"

def main (args : List String) : IO UInt32 := do
  if args.contains "--help" || args.contains "-h" then IO.println usage; return 0
  let o ← match parse {} args with
    | .ok o => pure o
    | .error e => IO.eprintln s!"leanto init: {e}\n{usage}"; return 2
  let c ← match ← configure o with
    | .ok c => pure c
    | .error e => IO.eprintln s!"leanto init: {e}"; return 2
  let d := c.dir
  let work : M Unit := do
    place c s!"{d}/lean-toolchain" (Leanto.Host.toolchain ++ "\n")
    lakefile c
    place c s!"{d}/.gitignore" tGitignore
    place c s!"{d}/{c.name}.lean" (c.render tRoot)
    place c s!"{d}/Specs/{c.name}.lean" (c.render tSpecs)
    place c s!"{d}/Proofs/{c.name}.lean" (c.render tProofs)
    if c.lang == "ts" then packageJson c else place c "bin/logic" (c.render tBinLogic) (exec := true)
    -- a TypeScript project with no tsconfig.json gets `.ts` imports
    -- (`tsImportsFor`), which plain `tsc` rejects (TS5097) without one that
    -- allows them: write it, once (it is the project's from then on)
    if c.lang == "ts" && c.tsImports == "ts" && !(← (c.host / "tsconfig.json").pathExists) then
      place c "tsconfig.json" tTsconfig
    appendLine c ".gitattributes" s!"{c.out}/** linguist-generated"
    place c ".github/workflows/logic.yml" (c.render tWorkflow)
    agentsBlock c "AGENTS.md"
    agentsBlock c "CLAUDE.md"
  let ((), r) ← work.run {}
  IO.println s!"leanto init in {c.host}:"
  for l in r.lines do IO.println l
  -- a toolchain other than leanto's makes everything after this fail
  if let some tc ← readIfExists (c.host / d / "lean-toolchain") then
    if tc.trimAscii.toString != Leanto.Host.toolchain then
      IO.eprintln s!"\nleanto init: {d}/lean-toolchain says {tc.trimAscii.toString}, but leanto {Leanto.Host.version} needs {Leanto.Host.toolchain}"
      return 1
  let mut built := false
  if c.build then
    let gen := if c.lang == "ts" then c.genScript else "bin/logic gen"
    let check := if c.lang == "ts" then c.checkScript else "bin/logic check"
    unless ← runSh c "Build and generate" gen do
      IO.eprintln s!"\nleanto init: generating failed (above). Fix {d}/, then run `{c.gen}`."; return 1
    unless ← runSh c "Check the proofs" check do
      IO.eprintln s!"\nleanto init: `{c.check}` failed (above)."; return 1
    built := true
  IO.print (nextSteps c built)
  if r.kept > 0 then
    IO.println s!"\n{r.kept} file(s) kept as they were (above): compare them with what init writes, or rerun with --force."
  return 0

end Leanto.Scaffold
