import LeantoFiles.Templates
import Lean.Data.Json
import Leanto.Host
import Leanto.Backend.Ruby.RubyConsts
import Leanto.Backend.Go.GoPaths
import Leanto.ModelFiles
import Leanto.Toml

/-!
# `leanto init`: scaffold a Lean project for leanto in a host repository

Writes, into the host project (default: the current directory, or the
parent of the current directory when that is a Lake project):

- `<dir>/` (default `logic/`): `lean-toolchain`, `lakefile.toml` requiring
  leanto (created, or completed with the libraries when `init.sh` or the
  user wrote only the `[[require]]`), `.gitignore`, a root module with an
  example, `Specs/<Name>.lean`, `proposals/README.md` and
  `Proofs/<Name>.lean`;
- the leanto skill in `.agents/skills/leanto/SKILL.md` and
  `.claude/skills/leanto/SKILL.md` (embedded from `skills/leanto/`, so a
  packaged binary carries the version it ships; like leanto's other
  files, a locally edited copy is kept and reported, `--force` restores
  it);
- the host wiring: `package.json` scripts (TypeScript; and a
  `tsconfig.json` if there is none) or `bin/logic` (other languages),
  `.gitattributes` marking the output generated, a CI workflow, a block for
  coding agents in `AGENTS.md` and `CLAUDE.md`, the generated directory
  excluded in the host's linter configuration (eslint, RuboCop, Steep, ruff)
  and, for Java, added to Maven's or Gradle's sources;

then builds the project, generates the code, runs `leanto check` and
prints what to do next. The templates are in `templates/` (embedded here,
so the release binary carries them). The scripts run `leanto gen`.

Run again at any time. Two kinds of file:
- **the user's**: the Lean sources, specs and proofs. Created when missing,
  never replaced, not even with `--force`.
- **leanto's**: everything else. `<dir>/.leanto-init.json` records the
  options given (a later run without them keeps them) and what init wrote
  last; a file of leanto's that still holds what init wrote is brought up to
  date (after `--out`, or a new leanto), one the user changed is kept and
  reported, unless `--force`.
-/

namespace Leanto.Cli.Scaffold
open LeantoFiles
open System Lean

def usage : String :=
  "usage: leanto init [options]      set up a Lean project for leanto in a host repository
  --lang ts|rb|py|go|rs|java   the host's language, one (default: detected from package.json,
                               Gemfile, pyproject.toml, go.mod, Cargo.toml, pom.xml/build.gradle)
  --dir <dir>                  the Lean project, relative to the host (default: logic)
  --out <dir>                  where generated code goes, relative to the host (default:
                               src/logic, lib/logic, logic_gen (src/<package>/logic_gen in a
                               Python src layout), gen/logic, src/generated/java)
  --name <Name>                the root Lean module (default: Logic)
  --ts-imports ts|js|bare      TypeScript import style (default: from tsconfig.json)
  --go-module <path>           Go: generate a module of its own with this path (and a go.mod
                               in --out) instead of packages of the host's module (default
                               when go.mod is found: <its module path>/<out>, no go.mod)
  --specs <lib>                the library holding your specs (default: detected
                               from lakefile.toml, else Specs)
  --proofs <lib>               the library holding their proofs (default: detected, else Proofs)
  --package <name>             Java: the generated classes' package (com.acme: com.acme.Logic;
                               default: pom.xml's groupId or build.gradle's group)
  --host <dir>                 the host project (default: the current directory, or its
                               parent when the current directory is a Lake project)
  --ref <tag|commit>           the leanto version a new lakefile.toml requires (default: v" ++
    Leanto.Host.version ++ "; a branch is pinned to its current commit)
  --leanto-path <dir>          require leanto from a local checkout instead (lakefile.toml
                               gets a path relative to itself, so it builds wherever that
                               layout exists; any absolute path draws a warning)
  --build                      also build, generate and check the project afterwards
                               (init itself only writes files; `bin/logic gen` and
                               `bin/logic check` do the rest, whenever you want)
  --force                      replace leanto's files that you changed (never your Lean
                               sources, specs or proofs)
Run again at any time: it adds what is missing, updates what it wrote before, keeps
what you changed, and remembers the options above (<dir>/.leanto-init.json)."

/-! ## Templates -/

def beginMarker : String := "<!-- leanto:begin (written by leanto init; it replaces this block only with --force) -->"
def endMarker : String := "<!-- leanto:end -->"

def gitUrl : String := "https://github.com/jordw/leanto.git"

/-- Where leanto is required from: a local checkout, or git at a revision
(`pinned`: the branch it was resolved from, `--ref main`). -/
inductive Source where
  | path (dir : String)
  | git (url rev : String) (pinned : Option String := none)

/-- `p` as an absolute path, relative to `base` when it is not: as `pwd -P`
gives it when it exists (symlinks resolved), else with `.` and `..` removed
as text. -/
def absolutePath (base p : String) : IO String := do
  let joined := if p.startsWith "/" then p else base ++ "/" ++ p
  if ← System.FilePath.pathExists joined then
    return (← IO.FS.realPath joined).toString
  let parts := (joined.splitOn "/").foldl (fun (acc : List String) s =>
    if s.isEmpty || s == "." then acc
    else if s == ".." then acc.dropLast
    else acc ++ [s]) []
  return "/" ++ "/".intercalate parts

/-- `to` as a path from the directory `fromDir`, both absolute: `../../leanto`.
A relative path is resolved from the lakefile's directory by Lake (checked
with Lake in the init lane's tests/init/path.sh). `init.sh` computes the
same text (its `relpath`). -/
def relativePath (fromDir to : String) : String :=
  let comps (s : String) : List String := (s.splitOn "/").filter (· ≠ "")
  let rec common : List String → List String → List String × List String
    | a :: xs, b :: ys => if a == b then common xs ys else (a :: xs, b :: ys)
    | xs, ys => (xs, ys)
  let (up, down) := common (comps fromDir) (comps to)
  let parts := up.map (fun _ => "..") ++ down
  if parts.isEmpty then "." else "/".intercalate parts

/-- The local path `lakefile.toml` requires leanto from: the `path = "…"` of
its `[[require]]` named leanto, if any (init.sh's awk reads it the same way). -/
def requiredPath? (text : String) : Option String :=
  let lines := (text.splitOn "\n").map fun l => l.trimAscii.toString
  let rec afterName : List String → Option (List String)
    | [] => none
    | l :: ls => if l == "name = \"leanto\"" then some ls else afterName ls
  let rec pathIn : List String → Option String
    | [] => none
    | l :: ls =>
      if l.startsWith "[" then none
      else if l.startsWith "path = \"" && l.endsWith "\"" then
        some ((l.drop 8).dropEnd 1).toString
      else pathIn ls
  (afterName lines).bind pathIn

/-- The `[[require]]` header of a new `lakefile.toml`. `init.sh` writes the
same text (tests/init/run.sh checks they agree). -/
def lakefileHeader (pkg : String) (source : Source) : String :=
  let src := match source with
    | .path p => s!"path = \"{p}\""
    | .git url rev none => s!"git = \"{url}\"\nrev = \"{rev}\""
    | .git url rev (some branch) =>
      s!"git = \"{url}\"\n# --ref {branch}, pinned to the commit it named. To update, run init.sh --ref {branch}\n# again, or put a tag or commit here and run `lake update leanto`.\nrev = \"{rev}\""
  s!"name = \"{pkg}\"\n\n[[require]]\nname = \"leanto\"\n{src}\n"

/-- `ref` as `git ls-remote` resolves it on the branches of `url`: a
branch's commit, or `none` (a tag or a commit, kept as given). -/
def branchCommit (url ref : String) : IO (Option String) := do
  if ref.length == 40 && ref.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then return none
  let out ← try IO.Process.output { cmd := "git", args := #["ls-remote", url, s!"refs/heads/{ref}"] }
    catch _ => return none
  if out.exitCode != 0 then return none
  let sha := (out.stdout.splitOn "\t").headD ""
  return if sha.length == 40 then some sha else none

/-! ## What init remembers: `<dir>/.leanto-init.json` -/

def stateFile : String := ".leanto-init.json"

/-- The options given to init (kept for its next runs), and what it last
wrote to leanto's files: a whole file's hash, a snippet's text. -/
structure Memory where
  options : Array (String × String) := #[]
  hashes : Array (String × String) := #[]
  snippets : Array (String × String) := #[]

def Memory.get (m : Array (String × String)) (k : String) : Option String :=
  (m.find? (·.1 == k)).map (·.2)

def Memory.toJson (m : Memory) : Json :=
  let obj (kvs : Array (String × String)) : Json :=
    Json.mkObj ((kvs.qsort (·.1 < ·.1)).toList.map fun (k, v) => (k, Json.str v))
  Json.mkObj [("comment", Json.str "Written by leanto init: the options it was given, and what it wrote (it updates files that still hold that). Commit it."),
    ("options", obj m.options), ("hashes", obj m.hashes), ("snippets", obj m.snippets)]

def Memory.ofJson (j : Json) : Memory :=
  let kvs (k : String) : Array (String × String) := match j.getObjVal? k with
    | .ok (.obj o) => o.toArray.filterMap fun ⟨k, v⟩ => match v with
      | .str s => some (k, s) | _ => none
    | _ => #[]
  { options := kvs "options", hashes := kvs "hashes", snippets := kvs "snippets" }

def textHash (s : String) : String := toString (hash s)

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
  /-- Java: `leanto gen --package` (empty: none). -/
  javaPackage : String := ""
  /-- The specs library and its directory (detected from the host's
  lakefile, or `--specs`); scripts and `check`/`gen --proofs` name it
  instead of assuming `Specs`. -/
  specsLib : String := "Specs"
  specsDir : String := "Specs"
  /-- The proofs library and its directory (as `specsLib`). -/
  proofsLib : String := "Proofs"
  proofsDir : String := "Proofs"
  source : Source
  /-- A new project gets the model convention (`leanto.toml`, one model
  folder, `leanto models` scripts); an existing project keeps its layout. -/
  convention : Bool := false
  force : Bool
  build : Bool
  /-- What the previous runs remembered. -/
  memory : Memory := {}
  /-- The options to remember: the previous ones, then this run's. -/
  options : Array (String × String) := #[]

def langName : String → String
  | "ts" => "TypeScript" | "rb" => "Ruby" | "py" => "Python"
  | "go" => "Go" | "rs" => "Rust" | "java" => "Java" | l => l

def defaultOut : String → String
  | "ts" => "src/logic" | "rb" => "lib/logic" | "py" => "logic_gen"
  | "java" => "src/generated/java" | _ => "gen/logic"

/-- The command with this host's language only (lakefile.toml). -/
def Config.exe (_ : Config) : String := "leanto"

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
  else if c.lang == "java" && !c.javaPackage.isEmpty then s!" --package {c.javaPackage}"
  else ""

/-- What the user types. -/
def Config.gen (c : Config) : String :=
  if c.lang == "ts" then "npm run logic:gen" else "bin/logic gen"
def Config.genDev (c : Config) : String :=
  if c.lang == "ts" then "npm run logic:gen-dev" else "bin/logic gen-dev"
def Config.check (c : Config) : String :=
  if c.lang == "ts" then "npm run logic:check" else "bin/logic check"
def Config.machines (c : Config) : String :=
  if c.lang == "ts" then "npm run logic:machines" else "bin/logic machines"
def Config.eval (c : Config) : String :=
  if c.lang == "ts" then "npm run -s logic:eval --" else "bin/logic eval"

/-- The other commands, by name: `lint`, `api`, `model`. -/
def Config.typed (c : Config) (cmd : String) : String :=
  if c.lang == "ts" then s!"npm run -s logic:{cmd}" else s!"bin/logic {cmd}"

/-- The commands, run from the host's root, through `<dir>/bootstrap.sh`:
it puts the pinned toolchain's lake first (whatever else is on PATH),
installing elan and Lean into `$ELAN_HOME` on first use (with consent:
interactive, `LEANTO_BOOTSTRAP_YES=1`, or `CI=true`). `gen` builds the
rules, specs and proofs and passes `--proofs Specs Proofs`, so the
approved specs land in the generated comments and a broken or missing
proof fails the run. Proposals are deliberately not passed: a proved
draft never appears as approved (`contractsFor` only counts specs whose
module is one of the `--proofs` modules). `gen-dev` (the rules only) is
for while a proof is being reworked; `check` builds everything and
checks drafts in `proposals/` too. `lake -d` keeps the caller's working
directory, so `eval`'s file arguments stay relative to it and `--out`
is host-relative. -/
def Config.boot (c : Config) (hostCmd : String) : String :=
  s!"LEANTO_HOST_COMMAND='{hostCmd}' sh {shQuote c.dir}/bootstrap.sh"
/-- Normal generation: build the rules, the approved specs and the proofs
of both approved and proposed specs, then generate with
`--proofs Specs Proofs`. -/
def Config.genScript (c : Config) : String :=
  let b := c.boot c.gen
  if c.convention then
    s!"{b} lake -d {shQuote c.dir} exe {c.exe} --root {shQuote c.dir} models update"
  else
    s!"{b} lake -d {shQuote c.dir} build {c.name} {c.specsLib} {c.proofsLib} && {b} lake -d {shQuote c.dir} exe {c.exe} --root {shQuote c.dir} gen {c.name} --to {c.lang} --out {shQuote c.out}{c.genOpts} --proofs {c.specsLib} {c.proofsLib}"
/-- Regeneration while a proof is being repaired: the rules only, no
contract blocks. Never the committed output. -/
def Config.genDevScript (c : Config) : String :=
  let b := c.boot c.genDev
  if c.convention then
    s!"{b} lake -d {shQuote c.dir} exe {c.exe} --root {shQuote c.dir} models update --without-proofs"
  else
    s!"{b} lake -d {shQuote c.dir} build {c.name} && {b} lake -d {shQuote c.dir} exe {c.exe} --root {shQuote c.dir} gen {c.name} --to {c.lang} --out {shQuote c.out}{c.genOpts}"
def Config.checkScript (c : Config) : String :=
  let b := c.boot c.check
  if c.convention then
    s!"{b} lake -d {shQuote c.dir} exe {c.exe} --root {shQuote c.dir} models check"
  else
    s!"{b} lake -d {shQuote c.dir} build && {b} lake -d {shQuote c.dir} exe {c.exe} --root {shQuote c.dir} check {c.specsDir} proposals {c.proofsDir}"
/-- `leanto machines check` through the bootstrap, for the CI workflow:
`check` (models check) does not run machines, so CI would otherwise
never run a machine a project added. -/
def Config.machinesScript (c : Config) : String :=
  let b := c.boot c.machines
  s!"{b} lake -d {shQuote c.dir} exe {c.exe} --root {shQuote c.dir} machines check"
/-- `npm run -s logic:eval -- '<expr>' [<file.json>...]`: from the host's
root (no `cd`, so file names are relative to it; the bootstrap pins the
toolchain by environment). Its build output goes to stderr, so stdout
stays the JSON value. With models, `LEANTO_MODEL` names another than the first. -/
def Config.leantoScript (c : Config) (cmd args : String) : String :=
  s!"{c.boot (c.typed cmd)} lake -d {shQuote c.dir} exe {c.exe} --root {shQuote c.dir} {args}"
/-- The npm scripts beside gen, check, eval and machines. -/
def Config.moreScripts (c : Config) : List (String × String) :=
  if c.convention then
    [("logic:lint", c.leantoScript "lint" "lint"), ("logic:api", c.leantoScript "api" s!"api --lang {c.lang}"),
     ("logic:models", c.leantoScript "models" "models"), ("logic:model", c.leantoScript "model" "model")]
  else
    [("logic:lint", c.leantoScript "lint" s!"lint {c.name} --to {c.lang}"), ("logic:api", c.leantoScript "api" s!"api {c.name} --lang {c.lang} --out {shQuote c.out}{c.genOpts}")]
def Config.evalScript (c : Config) : String :=
  let b := c.boot c.eval
  let lib := if c.convention then "${LEANTO_MODEL:-" ++ c.name ++ "}" else c.name
  let mod := if c.convention then lib ++ ".Api" else c.name
  s!"{b} lake -d {shQuote c.dir} exe {c.exe} --root {shQuote c.dir} eval {mod}"
def natType : String → String
  | "ts" => "`bigint`" | "rb" => "`Integer`" | "py" => "`int`"
  | "java" => "`BigInteger`" | "go" => "`rt.Nat`" | "rs" => "`Nat` (its runtime's big integer)"
  | _ => "a big integer"

def nat53Type : String → String
  | "ts" => "`number`" | "rb" => "`Integer`" | "py" => "`int`"
  | "java" => "`long`" | "go" => "`uint64`" | "rs" => "`u64`"
  | _ => "a 64-bit integer"

def langNotes : String → String
  | "ts" => "`Nat` and `Int` are `bigint` (`3n`). Structures are readonly interfaces, an `Array` or a `List` is a readonly array. A union is an object with a `tag` (`{ tag: \"card\", last4: \"1234\" }`), or a string (`\"red\"`) where no case has a field. An `Option` is the value or `null`; an `Option` of an `Option` or of a map is `{ val: … }` or `null`."
  | "rb" => "structures are records built with positional arguments (`LineItem.new(\"a\", 250, 3)`), functions are module functions (`Logic.subtotal(items)`), an `Array` is an Array. A union's cases are classes in it (`Pay::Card.new(\"1234\")`), or symbols where none has a field. An `Option` is the value or `nil`; an `Option` of an `Option` or of a map is in a box, so that `some none` isn't `none`."
  | "py" => "structures are frozen records with snake_case fields, an `Array` or a `List` is a tuple, and a `list` is refused: pass `tuple(xs)`. A union's cases are classes (`PayCard(\"1234\")`), or strings where none has a field. An `Option` is the value or `None`; an `Option` of an `Option` or of a map is in a box, so that `some none` isn't `none`."
  | "go" => "structures are structs; a `Nat` is an `rt.Nat` (`rt.NatOf(3)`), an `Int` an `rt.Int`, an `Array` or a `List` a slice. A union is an interface, and its cases structs (`PayCard{Last4: \"1234\"}`); where none has a field, it is a number with constants. An `Option` is a pointer, `nil` for none."
  | "java" => "structures are records; `Nat` and `Int` are `BigInteger`. A function takes any `java.util.List` for a `List`; for an `Array`, and in a record that you make, look at the signature: it can be an `Rt.Array`, `Rt.Array.of(a, b)`, or `Rt.Array.copyOf(list)`. A union is a sealed interface with a record for each case (`new Pay.Card(\"1234\")`), or an enum where none has a field. An `Option` is the value or `null`; an `Option` of an `Option` or of a map is in a box."
  | "rs" => "structures are structs; `Nat` and `Int` are big integers of the runtime (`Nat::from(3)`), a union is an enum. A function takes and returns lists as slices and `Vec`s, but a struct's field holds an `rt::Array` (`vec![…].into()`). A function takes `&Nat` for what it only reads and `Nat` for what it keeps, and a change to the rule can change which: look at the signature. A type that is made of itself has an `impl Drop`, so its fields can't be moved out: match on a reference, or clone."
  | _ => "structures are plain records or structs; `Nat` and `Int` are big integers; an `Array` is the language's own array or list."

/-- Go: the import path of the root module's package. -/
def Config.goImport (c : Config) : String :=
  s!"{c.goModule}/{Leanto.Backend.Go.pkgDir c.name.toName}" ++
    (if c.convention then "/api" else "")

/-- Python: the generated package's import path. In a src layout
(`src/<package>/`, no `src/__init__.py`) `src/` is not part of it. -/
def pyModule (out : String) (srcLayout : Bool) : String :=
  let out := if srcLayout && out.startsWith "src/" then (out.drop 4).toString else out
  out.replace "/" "."

def Config.notes (c : Config) (srcLayout : Bool) : String :=
  let n := (langNotes c.lang).replace "Logic." (c.name ++ ".")
  if c.lang == "go" then
    n ++ s!" Import `\"{c.goImport}\"` (the runtime: `\"{c.goModule}/rt\"`)." ++
      (if c.goInHost then s!" The packages are part of this module, so `go build ./...`, `go vet ./...` and `go test ./...` cover them." else "")
  else if c.lang == "py" then
    n ++ s!" Import `{pyModule c.out srcLayout}.{c.name.toLower}`."
  else if c.lang == "java" && !c.javaPackage.isEmpty then
    n ++ s!" The classes are in package `{c.javaPackage}` (`{c.javaPackage}.{c.name}`); {c.out}/ is a source root of the build, beside the hand-written src/main/java."
  else n

def Config.tomlOpts (c : Config) : String :=
  (if c.lang == "ts" && c.tsImports != "ts" then s!"ts-imports = \"{c.tsImports}\"\n" else "") ++
  (if c.lang == "go" then s!"go-module = \"{c.goModule}\"\n" ++
    (if c.goInHost then "no-go-mod = true\n" else "") else "") ++
  (if c.lang == "java" && !c.javaPackage.isEmpty then s!"package = \"{c.javaPackage}\"\n" else "")

def Config.vars (c : Config) (srcLayout : Bool) : List (String × String) :=
  [("name", c.name), ("dir", c.dir), ("out", c.out), ("lang", c.lang), ("exe", c.exe),
   ("lang_name", langName c.lang), ("gen", c.gen), ("gen_dev", c.genDev), ("check", c.check), ("eval", c.eval),
   ("out_from_dir", c.outFromDir), ("gen_opts", c.genOpts),
   ("specs_lib", c.specsLib), ("proofs_lib", c.proofsLib), ("specs_dir", c.specsDir), ("proofs_dir", c.proofsDir),
   ("machines", c.machines), ("machines_check", c.machinesScript),
   ("nat_type", natType c.lang), ("nat53_type", nat53Type c.lang), ("toml_opts", c.tomlOpts),
   ("lint", c.typed "lint"), ("api", c.typed "api"),
   ("model_new", if c.lang == "ts" then "npm run -s logic:model -- new" else "bin/logic model new"),
   ("lang_notes", c.notes srcLayout)]

/-- `host/src` holds a src-layout package: `src/` with no `__init__.py`. -/
def srcLayout (host : FilePath) : IO Bool := do
  return (← (host / "src").isDir) && !(← (host / "src" / "__init__.py").pathExists)

def Config.render (c : Config) (t : String) : IO String := do
  let sl ← srcLayout c.host
  return (c.vars sl).foldl (fun s (k, v) => s.replace ("{{" ++ k ++ "}}") v) t

/-! ## Writing files, idempotently -/

structure Report where
  lines : Array String := #[]
  kept : Nat := 0
  hashes : Array (String × String) := #[]
  snippets : Array (String × String) := #[]

abbrev M := StateT Report IO

def note (status : String) (path : String) : M Unit :=
  modify fun r => { r with lines := r.lines.push s!"  {status.pushn ' ' (10 - status.length)}{path}" }

def keep (path : String) (why : String) : M Unit := do
  note "kept" s!"{path} ({why}; --force replaces it)"
  modify fun r => { r with kept := r.kept + 1 }

/-- Remember what init wrote to leanto's file (or block) `key`. -/
def remember (key contents : String) : M Unit :=
  modify fun r => { r with hashes := r.hashes.push (key, textHash contents) }

def rememberSnippet (key text : String) : M Unit :=
  modify fun r => { r with snippets := r.snippets.push (key, text) }

def readIfExists (p : FilePath) : IO (Option String) := do
  if ← p.pathExists then return some (← IO.FS.readFile p) else return none

/-- Whether `old`, leanto's file or block `key`, is what init last wrote:
then it can be brought up to date without asking. -/
def Config.wroteLast (c : Config) (key old : String) : Bool :=
  Memory.get c.memory.hashes key == some (textHash old)

def write (p : FilePath) (contents : String) : IO Unit := do
  if let some d := p.parent then IO.FS.createDirAll d
  IO.FS.writeFile p contents

/-- Write leanto's file `host/rel`: created, unchanged, updated (it held
what init last wrote), replaced (`--force`) or kept (the user changed it). -/
def place (c : Config) (rel : String) (contents : String) (exec := false) : M Unit := do
  let p := c.host / rel
  match ← readIfExists p with
  | some old =>
    if old == contents then note "unchanged" rel; remember rel contents
    else if c.wroteLast rel old then write p contents; note "updated" rel; remember rel contents
    else if c.force then write p contents; note "replaced" rel; remember rel contents
    else keep rel "it differs from what init writes"
  | none =>
    write p contents
    note "created" rel
    remember rel contents
  if exec then
    let _ ← IO.Process.output { cmd := "chmod", args := #["+x", p.toString] }

/-- Write the user's file `host/rel` (Lean sources, specs, proofs) only if
it is missing: once there, it is theirs, whatever `--force` says. -/
def placeSource (c : Config) (rel : String) (contents : String) : M Unit := do
  let p := c.host / rel
  match ← readIfExists p with
  | some old => note (if old == contents then "unchanged" else "yours") rel
  | none => write p contents; note "created" rel

/-- The text before the first `needle`, and the text after it. -/
def splitFirst (s needle : String) : Option (String × String) :=
  match s.splitOn needle with
  | before :: rest@(_ :: _) => some (before, needle.intercalate rest)
  | _ => none

def contains (s needle : String) : Bool := (s.splitOn needle).length > 1

/-- Add `snippet` to the host's (existing) file `rel` with `insert`, as
leanto's snippet `key`: unchanged when it is there; the text init added
last time replaced by it (after `--out`); else inserted, or, when `insert`
finds no place, reported for the user to add. -/
def snippet (c : Config) (rel key snippet : String) (insert : String → Option String) (what : String) : M Unit := do
  let p := c.host / rel
  let some text ← readIfExists p | return
  if contains text snippet then
    note "unchanged" s!"{rel} ({what})"; rememberSnippet key snippet; return
  if let some old := Memory.get c.memory.snippets key then
    if !old.isEmpty && contains text old then
      IO.FS.writeFile p (text.replace old snippet)
      note "updated" s!"{rel} ({what})"; rememberSnippet key snippet; return
  match insert text with
  | some new =>
    IO.FS.writeFile p new
    note "updated" s!"{rel} ({what})"; rememberSnippet key snippet
  | none =>
    note "skipped" s!"{rel}: add {what} yourself: {snippet.trimAscii}"


end Leanto.Cli.Scaffold
