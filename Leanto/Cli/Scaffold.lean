import LeantoFiles.Templates
import Lean.Data.Json
import Leanto.Host
import Leanto.Backend.Ruby.RubyConsts
import Leanto.Backend.Go.GoPaths
import Leanto.ModelFiles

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

/-! ## lakefile.toml -/

def libNames (c : Config) : String :=
  if c.convention then s!"[\"{c.name}\"]"
  else s!"[\"{c.name}\", \"{c.specsLib}\", \"Proposals\", \"{c.proofsLib}\"]"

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
  -- an earlier run that did not find the host's own spec/proof
  -- libraries wrote `Specs`/`Proofs` tables (and default targets) for
  -- directories that do not exist; now that other libraries are chosen,
  -- remove exactly what init wrote, and only while the directory is absent
  let onDisk := old
  let mut old := old
  for (n, chosen) in [("Specs", c.specsLib), ("Proofs", c.proofsLib)] do
    let block := s!"[[lean_lib]]\nname = \"{n}\"\nglobs = [\"{n}.+\"]\n"
    let absent := !(← (c.host / c.dir / n).isDir) && !(← (c.host / c.dir / (n ++ ".lean")).pathExists)
    if chosen != n && absent && (old.splitOn block).length == 2 then
      old := (old.replace ("\n" ++ block) "").replace block ""
      old := "\n".intercalate ((old.splitOn "\n").map fun l =>
        if l.startsWith "defaultTargets" then (l.replace s!", \"{n}\"" "").replace s!"\"{n}\", " "" else l)
      note "removed" s!"{c.dir}/lakefile.toml: the {n} library an earlier run added ({chosen} holds them)"
  -- the libraries init wires, and the tables that declare them
  let hasLib (n : String) := (old.splitOn s!"[[lean_lib]]\nname = \"{n}\"").length > 1
  let libEntry (n dir : String) : List (String × String) :=
    if hasLib n then [] else [(n, s!"[[lean_lib]]\nname = \"{n}\"\nglobs = [\"{dir}.+\"]\n")]
  -- an earlier convention run wrote the model library with exactly
  -- `roots = ["<Name>.Api", "<Name>.Proof", "<Name>.Spec"]`: a
  -- `<Name>/Machine.lean` added since is then no Lake target. Bring
  -- that exact line up to the glob the current stanza writes; any
  -- other roots line is the host's and is left alone (the commands
  -- that need the module name the exact line to change).
  if c.convention then
    let rootsLine := s!"roots = [\"{c.name}.Api\", \"{c.name}.Proof\", \"{c.name}.Spec\"]"
    if (old.splitOn rootsLine).length == 2 then
      old := old.replace rootsLine s!"globs = [\"{c.name}.+\"]"
      note "updated" s!"{c.dir}/lakefile.toml: the {c.name} library now uses globs = [\"{c.name}.+\"] (covers a Machine.lean beside the model)"
  -- `Machines/<Name>/Machine.lean` (a machine combining models) is no
  -- model's submodule: its own glob library. Declared in a new lakefile
  -- (and when completing one) so a Machines folder created later is
  -- covered with no lakefile edit; in an existing lakefile that covers
  -- the model already, added only once a Machines folder is there to
  -- cover (otherwise `leanto machines check` names the exact stanza).
  let wantMachines := created || !hasLib c.name || (← (c.host / c.dir / "Machines").isDir)
  let wanted : List (String × String) :=
    if c.convention then
      [(c.name, Leanto.ModelFiles.lakeStanza c.name
        [c.name ++ ".Api", c.name ++ ".Proof", c.name ++ ".Spec"])] ++
      (if wantMachines then
        [("Machines", "[[lean_lib]]\nname = \"Machines\"\nglobs = [\"Machines.+\"]\n")]
       else [])
    else
      [(c.name, s!"[[lean_lib]]\nname = \"{c.name}\"\n")] ++
      libEntry c.specsLib c.specsDir ++
      [("Proposals", "[[lean_lib]]\nname = \"Proposals\"\nglobs = [\"proposals.+\"]\n")] ++
      libEntry c.proofsLib c.proofsDir
  let missing := wanted.filter fun (n, _) => !hasLib n
  -- default targets: a single-line `defaultTargets = [...]` gains the
  -- missing libraries (keeping the host's own entries and order); with
  -- none, one is added after the package's `name = ` line (the first
  -- one: the others are in tables). A multi-line array is left alone:
  -- the libraries are still declared, buildable by name.
  let quoted (l : String) : List String :=
    (l.splitOn "\"").zipIdx.filterMap fun (tok, i) => if i % 2 == 1 then some tok else none
  let lines := old.splitOn "\n"
  let lines := match lines.findIdx? (·.startsWith "defaultTargets") with
    | some i =>
      let l := lines[i]!
      let present := quoted l
      -- the Machines library is declared, not a default target: it is
      -- built by `leanto machines check` when a machine is present
      let add := (wanted.map (·.1)).filter fun n => !present.contains n && !(c.convention && n == "Machines")
      if add.isEmpty || !(l.splitOn "]").length > 1 then lines
      else lines.take i ++ [s!"defaultTargets = [{", ".intercalate ((present ++ add).map fun n => s!"\"{n}\"")}]"] ++ lines.drop (i + 1)
    | none => match lines.findIdx? (·.startsWith "name = ") with
      | some i => lines.take (i + 1) ++ [s!"defaultTargets = {libNames c}"] ++ lines.drop (i + 1)
      | none => s!"defaultTargets = {libNames c}" :: lines
  let base := "\n".intercalate lines
  if created then
    if c.convention then
      write p (base ++ "\n" ++ "\n".intercalate (wanted.map (·.2)))
      note "created" rel; return
    else if c.specsLib == "Specs" && c.proofsLib == "Proofs" then
      write p (base ++ (← c.render tLibs))
    else
      write p (base ++ "\n" ++ "\n".intercalate (wanted.map (·.2)))
    note "created" rel; return
  if missing.isEmpty && base == onDisk then
    note "unchanged" rel; return
  if missing.isEmpty then
    write p base; note "updated" rel; return
  -- an existing host (say, from 0.7) keeps its lakefile and its specs;
  -- init only adds what is missing, so a rerun adds nothing twice
  -- completing init.sh's bare require (every library missing) writes
  -- the same appended template a fresh lakefile gets, so the two
  -- bootstrap paths agree byte for byte (tests/init compares them)
  if !c.convention && missing.length == wanted.length && c.specsLib == "Specs" && c.proofsLib == "Proofs" then
    let sep := if base.endsWith "\n" then "" else "\n"
    write p (base ++ sep ++ (← c.render tLibs))
    note "completed" rel; return
  let sep := if base.isEmpty || base.endsWith "\n\n" then "" else if base.endsWith "\n" then "\n" else "\n\n"
  let extra := "\n".intercalate (missing.map (·.2))
  write p (base ++ sep ++ extra)
  note "completed" rel

/-! ## Host files -/

/-- Add `"logic:gen"`, `"logic:check"` and `"logic:eval"` to package.json's
scripts, textually (the rest of the file keeps its formatting), then check
the result parses and holds them. A script that still runs what init wrote
last is updated. A host without a package.json gets one with these
(and `type: module`, which the generated imports are for): the commands that init and its files name are these scripts. -/
def packageJson (c : Config) : M Unit := do
  let rel := "package.json"
  let p := c.host / rel
  let there ← readIfExists p
  let text := there.getD "{\n  \"private\": true,\n  \"type\": \"module\"\n}\n"
  let wanted := [("logic:gen", c.genScript), ("logic:gen-dev", c.genDevScript), ("logic:check", c.checkScript), ("logic:eval", c.evalScript)] ++
    (if c.convention then [("logic:machines", c.machinesScript)] else []) ++ c.moreScripts
  let .ok json := Json.parse text | keep rel "it is not valid JSON"; return
  let scripts := (json.getObjVal? "scripts").toOption
  let current k := scripts.bind fun s => (s.getObjValAs? String k).toOption
  let mut text := text
  let mut missing := #[]
  let mut replaced := #[]
  for (k, v) in wanted do
    match current k with
    | some old =>
      rememberSnippet s!"{rel}#{k}" (if old == v then v else old)
      if old == v then continue
      let ours := Memory.get c.memory.snippets s!"{rel}#{k}" == some old
      if !ours && !c.force then keep s!"{rel} script {k}" "it runs something else"; continue
      -- the first occurrence of the old value after the key
      let some (pre, post) := splitFirst text s!"\"{k}\"" | continue
      let some (mid, rest) := splitFirst post (Json.str old).compress | continue
      text := pre ++ s!"\"{k}\"" ++ mid ++ (Json.str v).compress ++ rest
      replaced := replaced.push k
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
  let names := ", ".intercalate (wanted.map (·.1))
  if there == some text then note "unchanged" s!"{rel} (scripts {names})"; return
  -- the edit must leave valid JSON with exactly the scripts we meant
  let ok := match Json.parse text with
    | .ok j => wanted.all fun (k, v) =>
        let got := ((j.getObjVal? "scripts").toOption.bind fun s => (s.getObjValAs? String k).toOption)
        got == some v || (got.isSome && !c.force && !replaced.contains k)
    | .error _ => false
  if !ok then
    keep rel s!"could not edit it safely: add the scripts yourself: \"logic:gen\": {(Json.str c.genScript).compress}"; return
  IO.FS.writeFile p text
  for (k, v) in wanted do
    if (missing.map (·.1)).contains k || replaced.contains k then
      modify fun r => { r with snippets := (r.snippets.filter (·.1 != s!"{rel}#{k}")).push (s!"{rel}#{k}", v) }
  note (if there.isSome then "updated" else "created") s!"{rel} (scripts {names})"

/-- `.gitattributes`: the output marked generated (the line init added for
an earlier `--out` is replaced). -/
def gitattributes (c : Config) : M Unit := do
  let rel := ".gitattributes"
  let line := s!"{c.out}/** linguist-generated"
  let p := c.host / rel
  let old := (← readIfExists p).getD ""
  let lines := old.splitOn "\n"
  rememberSnippet rel line
  if lines.contains line then note "unchanged" rel; return
  if let some prev := Memory.get c.memory.snippets rel then
    if lines.contains prev then
      IO.FS.writeFile p ("\n".intercalate (lines.map fun l => if l == prev then line else l))
      note "updated" s!"{rel} ({line})"; return
  let sep := if old.isEmpty || old.endsWith "\n" then "" else "\n"
  IO.FS.writeFile p (old ++ sep ++ line ++ "\n")
  note (if old.isEmpty then "created" else "updated") s!"{rel} ({line})"

/-- The agents block, between markers, in `host/rel`. -/
def agentsBlock (c : Config) (rel : String) : M Unit := do
  let block := beginMarker ++ "\n" ++
    (← c.render (if c.convention then tAgentsModels else tAgents)) ++ endMarker ++ "\n"
  let key := s!"{rel}#leanto"
  let p := c.host / rel
  match ← readIfExists p with
  | none => IO.FS.writeFile p block; note "created" rel; remember key block
  | some old =>
    match splitFirst old beginMarker with
    | none =>
      let sep := if old.isEmpty then "" else if old.endsWith "\n\n" then "" else if old.endsWith "\n" then "\n" else "\n\n"
      IO.FS.writeFile p (old ++ sep ++ block); note "updated" s!"{rel} (leanto block appended)"
      remember key block
    | some (pre, post) =>
      let (cur, rest) := match splitFirst post endMarker with
        | some (b, r) => (beginMarker ++ b ++ endMarker ++ "\n", if r.startsWith "\n" then (r.drop 1).toString else r)
        | none => (beginMarker ++ post, "")
      let new := pre ++ block ++ rest
      if new == old then note "unchanged" s!"{rel} (leanto block)"; remember key block
      else if c.wroteLast key cur then
        IO.FS.writeFile p new; note "updated" s!"{rel} (leanto block)"; remember key block
      else if c.force then IO.FS.writeFile p new; note "replaced" s!"{rel} (leanto block)"; remember key block
      else keep s!"{rel} (leanto block)" "it differs from what init writes"

/-! ## Linters and build files: the generated code excluded, or added -/

/-- `text` with `ins` inserted after the first `open` that follows `after`. -/
def insertAfter (text after : String) (opens : List String) (ins : String) : Option String := do
  let (pre, post) ← splitFirst text after
  -- the first of `opens` in `post`
  let cands := opens.filterMap fun o => (splitFirst post o).map fun (a, b) => (a, o, b)
  let (a, o, b) ← cands.foldl (fun best x => match best with
    | none => some x
    | some y => if x.1.length < y.1.length then some x else some y) none
  -- only whitespace (or `(` before a `[`) between: `export default [`,
  -- `tseslint.config(`, `defineConfig([`
  if !(a.all fun ch => ch.isWhitespace || ch.isAlphanum || ch == '.' || ch == '(') then none
  return pre ++ after ++ a ++ o ++ ins ++ b

/-- The sections of a YAML file at the top level: is `key:` one? -/
def yamlTopKey (text key : String) : Bool :=
  (text.splitOn "\n").any fun l => l.startsWith (key ++ ":")

/-- eslint (TypeScript): a global ignore at the head of a flat config's
array, or a line in `.eslintignore` for an `.eslintrc` one. -/
def eslint (c : Config) : M Unit := do
  let pat := s!"{c.out}/"
  for f in ["eslint.config.js", "eslint.config.mjs", "eslint.config.cjs", "eslint.config.ts", "eslint.config.mts"] do
    if ← (c.host / f).pathExists then
      let s := s!"\{ ignores: [\"{pat}\"] }, // generated by leanto"
      snippet c f "eslint" s (what := "an ignore for the generated code") fun text =>
        let ins := "\n  " ++ s
        insertAfter text (if contains text "module.exports" then "module.exports" else "export default") ["[", "("] ins
          |>.map fun t =>
            -- `tseslint.config([` / `defineConfig([`: inside the array
            if contains t (s!"(" ++ ins ++ "\n  [") then text else t
      return
  for f in [".eslintrc", ".eslintrc.js", ".eslintrc.cjs", ".eslintrc.json", ".eslintrc.yml", ".eslintrc.yaml"] do
    if ← (c.host / f).pathExists then
      let p := c.host / ".eslintignore"
      unless ← p.pathExists do IO.FS.writeFile p ""
      snippet c ".eslintignore" "eslintignore" pat (what := "the generated code") fun text =>
        some (text ++ (if text.isEmpty || text.endsWith "\n" then "" else "\n") ++ pat ++ "\n")
      return

/-- RuboCop and Steep (Ruby). -/
def rubyLinters (c : Config) : M Unit := do
  let item := s!"    - \"{c.out}/**/*\" # generated by leanto"
  snippet c ".rubocop.yml" "rubocop" item (what := "an Exclude for the generated code") fun text =>
    let lines := text.splitOn "\n"
    if !yamlTopKey text "AllCops" then
      -- RuboCop's own default excludes are kept: AllCops: Exclude replaces them
      some (text ++ (if text.endsWith "\n" then "" else "\n") ++
        s!"\nAllCops:\n  Exclude:\n{item}\n    - \"node_modules/**/*\"\n    - \"tmp/**/*\"\n    - \"vendor/**/*\"\n    - \".git/**/*\"\n")
    else
      match lines.findIdx? (·.startsWith "AllCops:") with
      | none => none
      | some i =>
        -- AllCops's own lines: indented, up to the next top-level key
        let body := (lines.drop (i + 1)).takeWhile fun l => l.isEmpty || l.startsWith " " || l.startsWith "#"
        match body.findIdx? (·.trimAscii.toString == "Exclude:") with
        | some j =>
          let k := i + 1 + j + 1
          some ("\n".intercalate (lines.take k ++ [item] ++ lines.drop k))
        | none =>
          if body.any (·.trimAscii.toString.startsWith "Exclude") then none
          else some ("\n".intercalate (lines.take (i + 1) ++ ["  Exclude:", item] ++ lines.drop (i + 1)))
  let s := s!"  signature \"{c.out}/sig\"\n  ignore \"{c.out}\" # generated by leanto\n"
  snippet c "Steepfile" "steep" s (what := "the generated code's signatures, and an ignore") fun text =>
    let lines := text.splitOn "\n"
    match lines.findIdx? fun l => l.startsWith "target " && (l.trimAsciiEnd.toString.endsWith " do") with
    | some i => some ("\n".intercalate (lines.take (i + 1)) ++ "\n" ++ s ++ "\n".intercalate (lines.drop (i + 1)))
    | none => none

/-- ruff (Python): `extend-exclude`, in `ruff.toml` or pyproject.toml's
`[tool.ruff]` (added when pyproject.toml names ruff). -/
def ruff (c : Config) : M Unit := do
  let s := s!"extend-exclude = [\"{c.out}\"] # generated by leanto"
  let what := "an exclude for the generated code"
  let tomlInsert (header : Option String) (text : String) : Option String :=
    let lines := text.splitOn "\n"
    match header with
    | none =>
      -- ruff.toml: top-level keys come before the first table
      if lines.any (·.startsWith "extend-exclude") then none
      else some (s ++ "\n" ++ text)
    | some h =>
      match lines.findIdx? (·.trimAscii.toString == h) with
      | some i =>
        let body := (lines.drop (i + 1)).takeWhile (!·.startsWith "[")
        if body.any (·.startsWith "extend-exclude") then none
        else some ("\n".intercalate (lines.take (i + 1) ++ [s] ++ lines.drop (i + 1)))
      | none =>
        if contains text "ruff" then
          some (text ++ (if text.endsWith "\n" then "" else "\n") ++ s!"\n{h}\n{s}\n")
        else none
  for f in ["ruff.toml", ".ruff.toml"] do
    if ← (c.host / f).pathExists then
      snippet c f "ruff" s (what := what) (tomlInsert none); return
  let some text ← readIfExists (c.host / "pyproject.toml") | return
  if contains text "ruff" then
    snippet c "pyproject.toml" "ruff" s (what := what) (tomlInsert (some "[tool.ruff]"))

/-- Java: `out` a source root of Maven (build-helper-maven-plugin) or
Gradle (`sourceSets`), beside the hand-written src/main/java. -/
def javaBuild (c : Config) : M Unit := do
  if c.out == "src/main/java" then return
  let plugin := s!"      <plugin>
        <!-- added by leanto init: {c.out} (generated from {c.dir}/ by `bin/logic gen`) is a source root -->
        <groupId>org.codehaus.mojo</groupId>
        <artifactId>build-helper-maven-plugin</artifactId>
        <version>3.6.0</version>
        <executions>
          <execution>
            <id>leanto-generated-sources</id>
            <phase>generate-sources</phase>
            <goals><goal>add-source</goal></goals>
            <configuration>
              <sources><source>{c.out}</source></sources>
            </configuration>
          </execution>
        </executions>
      </plugin>
"
  snippet c "pom.xml" "pom" plugin (what := s!"build-helper-maven-plugin adding {c.out}") fun text => do
    if contains text "build-helper-maven-plugin" then none
    -- the project's <build><plugins>, not <pluginManagement>'s
    match splitFirst text "<build>" with
    | some (pre, post) =>
      let (bpre, bpost) ← splitFirst post "</build>"
      let skip := match splitFirst bpre "</pluginManagement>" with
        | some (a, _) => a ++ "</pluginManagement>"
        | none => ""
      let after := (bpre.drop skip.length).toString
      match splitFirst after "<plugins>" with
      | some (a, b) =>
        let b := if b.startsWith "\n" then (b.drop 1).toString else b
        return pre ++ "<build>" ++ skip ++ a ++ "<plugins>\n" ++ plugin ++ b ++ "</build>" ++ bpost
      | none =>
        return pre ++ "<build>" ++ bpre ++ "  <plugins>\n" ++ plugin ++ "    </plugins>\n  </build>" ++ bpost
    | none =>
      let (pre, post) ← splitFirst text "</project>"
      return pre ++ "  <build>\n    <plugins>\n" ++ plugin ++ "    </plugins>\n  </build>\n</project>" ++ post
  for f in ["build.gradle", "build.gradle.kts"] do
    let s := s!"sourceSets[\"main\"].java.srcDir(\"{c.out}\") // generated by leanto from {c.dir}/"
    snippet c f "gradle" s (what := s!"{c.out} as a source directory") fun text =>
      some (text ++ (if text.endsWith "\n" then "" else "\n") ++ "\n" ++ s ++ "\n")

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

/-- A TOML string value `key = "v"` in `text` (after `[section]` if given,
before the next table). -/
def tomlString (text key : String) (sect : Option String := none) : Option String :=
  let lines := text.splitOn "\n"
  let lines := match sect with
    | none => lines.takeWhile (fun (l : String) => !l.trimAscii.toString.startsWith "[")
    | some s => match lines.findIdx? (fun (l : String) => l.trimAscii.toString == s) with
      | some i => (lines.drop (i + 1)).takeWhile (fun (l : String) => !l.trimAscii.toString.startsWith "[")
      | none => []
  lines.findSome? fun (l : String) =>
    let l := l.trimAscii.toString
    match splitFirst l "=" with
    | some (k, v) =>
      let v := v.trimAscii.toString
      if k.trimAscii.toString == key && v.startsWith "\"" then
        some ((v.drop 1).takeWhile (· != '"')).toString
      else none
    | none => none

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

/-! ## Running it -/

def runSh (c : Config) (title script : String) (quiet := false) : IO (Option String) := do
  unless quiet do IO.println s!"\n== {title}: {script}"
  -- the nested `lake` must not inherit this process's Lake environment
  let unset : Array (String × Option String) :=
    #["LAKE", "LAKE_HOME", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_AR", "LEAN_CC",
      "LAKE_PKG_URL_MAP", "DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH"].map (·, none)
  if quiet then
    let out ← IO.Process.output { cmd := "sh", args := #["-c", script], cwd := some c.host, env := unset }
    return if out.exitCode == 0 then some out.stdout else none
  let child ← IO.Process.spawn
    { cmd := "sh", args := #["-c", script], cwd := some c.host, env := unset }
  return if (← child.wait) == 0 then some "" else none

/-- The names `@[leanto]` marks in the root module, as `leanto list` prints
them (`Logic.subtotal`), the root's prefix removed; only those of the root's
namespace, without dots (a function or type the app calls by that name). -/
def exportedNames (c : Config) : IO (List String) := do
  let mod := if c.convention then c.name ++ ".Api" else c.name
  let some out ← runSh c "" (quiet := true)
      s!"LEANTO_BOOTSTRAP_YES=1 sh {shQuote c.dir}/bootstrap.sh lake -d {shQuote c.dir} exe {c.exe} --root {shQuote c.dir} list {mod} 2>/dev/null"
    | return []
  return (out.splitOn "\n").filterMap fun l =>
    let l := l.trimAscii.toString
    if l.startsWith (c.name ++ ".") then
      let n := (l.drop (c.name.length + 1)).toString
      if n.isEmpty || contains n "." then none else some n
    else none

def snakeCase (s : String) : String := Id.run do
  let mut out := ""
  let cs := s.toList
  for i in [0:cs.length] do
    let ch := cs[i]!
    if ch.isUpper then
      let prevLower := i > 0 && (cs[i-1]!.isLower || cs[i-1]!.isDigit)
      let nextLower := i + 1 < cs.length && cs[i+1]!.isLower && i > 0 && cs[i-1]!.isUpper
      if prevLower || nextLower then out := out.push '_'
      out := out.push ch.toLower
    else out := out.push ch
  return out

def nextSteps (c : Config) (built : Bool) (names : List String) : IO String := do
  let d := c.dir
  let sl ← srcLayout c.host
  -- the names: the rules' own (leanto list), the example's if none are known
  let names := if names.isEmpty then ["LineItem", "subtotal", "discounted"] else names
  let fns := names.filter (·.front.isLower)
  let tys := names.filter (·.front.isUpper)
  let some3 (xs : List String) := xs.take 3
  -- the starter example's names: then the example below runs as written
  let starter := tys.contains "LineItem" && fns.contains "subtotal" && fns.contains "discounted"
  let use := match c.lang with
    | "ts" =>
      let base := if c.convention then c.name ++ "/Api" else c.name
      let ext := if c.tsImports == "bare" then "" else "." ++ c.tsImports
      let file := s!"{c.out}/{base}{ext}"
      let eg := if c.out.startsWith "src/" then s!" (from a file in src/: \"./{(c.out.drop 4).toString}/{base}{ext}\")" else ""
      s!"import \{ {", ".intercalate (some3 fns ++ (some3 tys).map ("type " ++ ·))} } from \"./{file}\"{eg} (the path from your file to {file})"
    | "rb" =>
      let path := if c.convention then s!"{snakeCase c.name}/api" else snakeCase c.name
      s!"require_relative \"{c.out}/{path}\" (relative to your file)"
    | "py" =>
      let path := if c.convention then s!".{snakeCase c.name}.api" else s!".{snakeCase c.name}"
      let ids := some3 (fns.map snakeCase) ++ some3 tys
      s!"from {pyModule c.out sl}{path} import {", ".intercalate ids}"
    | "go" =>
      if c.goInHost then
        s!"import \"{c.goImport}\" (the runtime: \"{c.goModule}/rt\")"
      else
        s!"`go mod edit -require={c.goModule}@v0.0.0 -replace={c.goModule}=./{c.out}` in your module, then import \"{c.goImport}\""
    | "rs" =>
      let krate := snakeCase c.name
      let modp := if c.convention then s!"{snakeCase c.name}::api" else snakeCase c.name
      s!"add {c.out}/ to Cargo.toml as a path dependency ({krate} = \{ path = \"{c.out}\" }), then `use {krate}::{modp}::\{{", ".intercalate (some3 tys ++ some3 (fns.map snakeCase))}}`"
    | _ =>
      -- (gen puts a class that has no package in `gen`)
      let cls := (if c.javaPackage.isEmpty then (if c.convention then "" else "gen.") else c.javaPackage ++ ".") ++
        (if c.convention then (snakeCase c.name) ++ ".Api" else c.name)
      s!"import {cls}; ({c.out}/ is a source root{if c.out == "src/main/java" then "" else ": pom.xml or build.gradle adds it"})"
  -- a complete example beside the import, for the starter rules: it runs
  -- as written (the smoke tests in tests/init/ run the py/ts/go ones)
  let snippet : Option (String × String × String) := if !starter then none else match c.lang with
    | "ts" =>
      let base := if c.convention then c.name ++ "/Api" else c.name
      let ext := if c.tsImports == "bare" then "" else "." ++ c.tsImports
      some ("example.ts at the project root", "ts",
        s!"import \{ discounted, subtotal, type LineItem } from \"./{c.out}/{base}{ext}\";\n" ++
        "const items: readonly LineItem[] = [\n" ++
        "  { sku: \"a\", unitCents: 250n, qty: 3n },\n" ++
        "  { sku: \"b\", unitCents: 99n, qty: 1n },\n" ++
        "];\n" ++
        "console.log(discounted(subtotal(items), 10n));")
    | "rb" =>
      let path := if c.convention then s!"{snakeCase c.name}/api" else snakeCase c.name
      let ns := if c.convention then s!"{c.name}::Api" else c.name
      some ("example.rb at the project root", "ruby",
        s!"require_relative \"{c.out}/{path}\"\n\n" ++
        s!"items = [{ns}::LineItem.new(\"a\", 250, 3), {ns}::LineItem.new(\"b\", 99, 1)]\n" ++
        s!"puts {ns}.discounted({ns}.subtotal(items), 10)")
    | "py" =>
      let extra := (fns.filter fun f => f != "subtotal" && f != "discounted").map snakeCase
      let ids := ", ".intercalate (["LineItem", "subtotal", "discounted"] ++ extra)
      let modp := pyModule c.out sl ++ (if c.convention then s!".{snakeCase c.name}.api" else s!".{snakeCase c.name}")
      some ("example.py at the project root", "python",
        s!"from {modp} import {ids}\n\n" ++
        "# An Array argument is a tuple: one pair of parentheses, commas between items.\n" ++
        "items = (LineItem(sku=\"a\", unit_cents=250, qty=3), LineItem(sku=\"b\", unit_cents=99, qty=1))\n" ++
        "print(discounted(subtotal(items), 10))")
    | "go" =>
      let alias := (c.goImport.splitOn "/").getLastD "api"
      some ("cmd/shop/main.go", "go",
        "package main\n\n" ++
        "import \"fmt\"\n" ++
        s!"import \"{c.goImport}\"\n" ++
        s!"import \"{c.goModule}/rt\"\n\n" ++
        "func main() {\n" ++
        s!"\titems := []{alias}.LineItem\{\n" ++
        "\t\t{Sku: \"a\", UnitCents: rt.NatOf(250), Qty: rt.NatOf(3)},\n" ++
        "\t\t{Sku: \"b\", UnitCents: rt.NatOf(99), Qty: rt.NatOf(1)},\n" ++
        "\t}\n" ++
        s!"\tfmt.Println({alias}.Discounted({alias}.Subtotal(items), rt.NatOf(10)))\n" ++
        "}")
    | "rs" =>
      let krate := snakeCase c.name
      let modp := if c.convention then s!"{snakeCase c.name}::api" else snakeCase c.name
      some ("src/main.rs in a binary crate that depends on the generated crate by path", "rust",
        s!"use {krate}::{modp}::\{discounted, subtotal, LineItem};\n" ++
        s!"use {krate}::rt::\{self, Nat};\n\n" ++
        "fn main() {\n" ++
        "    let items = rt::Array::from(vec![\n" ++
        "        LineItem { sku: \"a\".to_string(), unit_cents: Nat::from(250), qty: Nat::from(3) },\n" ++
        "        LineItem { sku: \"b\".to_string(), unit_cents: Nat::from(99), qty: Nat::from(1) },\n" ++
        "    ]);\n" ++
        "    println!(\"{}\", discounted(&subtotal(&items), &Nat::from(10)));\n" ++
        "}")
    | _ =>
      -- (gen puts a class that has no package in `gen`)
      let cls := (if c.javaPackage.isEmpty then (if c.convention then "" else "gen.") else c.javaPackage ++ ".") ++
        (if c.convention then (snakeCase c.name) ++ ".Api" else c.name)
      let short := (cls.splitOn ".").getLastD cls
      some ("Main.java", "java",
        s!"import {cls};\n" ++
        "import java.math.BigInteger;\n" ++
        "import leanto.Rt;\n\n" ++
        "public class Main {\n" ++
        "  public static void main(String[] args) {\n" ++
        s!"    var items = Rt.Array.of(new {short}.LineItem(\"a\", BigInteger.valueOf(250), BigInteger.valueOf(3)),\n" ++
        s!"        new {short}.LineItem(\"b\", BigInteger.valueOf(99), BigInteger.valueOf(1)));\n" ++
        s!"    System.out.println({short}.discounted({short}.subtotal(items), BigInteger.valueOf(10)));\n" ++
        "  }\n" ++
        "}")
  let indented (code : String) : String :=
    "\n".intercalate ((code.splitOn "\n").map fun l => "     " ++ l)
  let modelFiles := if c.convention then
      s!"{d}/{c.name}/Api.lean (specs in {d}/{c.name}/Spec.lean, proofs in {d}/{c.name}/Proof.lean)"
    else s!"{d}/{c.name}.lean (specs in {d}/{c.specsDir}/{c.name}.lean, proofs in {d}/{c.proofsDir}/{c.name}.lean)"
  return "\nNext:\n" ++
    (match c.goOld with
      | some v => s!"  - go.mod says go {v}, and the generated code needs go {Leanto.Backend.Go.goVersion} or later: run `go mod edit -go={Leanto.Backend.Go.goVersion}`.\n"
      | none => "") ++
    (if built then s!"  1. Generated already by this init; regenerate any time with `{c.gen}`.\n"
      else s!"  1. Generate the code: `{c.gen}`\n") ++
    (match snippet with
      | some (loc, lang, code) =>
        s!"  2. Use it — {loc} (prints the discounted total):\n" ++
        (if c.lang == "go" && !c.goInHost then
          s!"     First, in your module: `go mod edit -require={c.goModule}@v0.0.0 -replace={c.goModule}=./{c.out}`.\n" else "") ++
        s!"     ```{lang}\n" ++ indented code ++ "\n     ```\n"
      | none => s!"  2. Use the generated code: {use}\n") ++
    s!"  3. `{c.gen}` builds the rules, specs and proofs and regenerates {c.out}/ (the output to commit); `{c.genDev}` regenerates from the rules alone while a proof is broken — do not commit its output. Never edit {c.out}/ by hand.\n" ++
    s!"  4. Edit {modelFiles}; `{c.check}` checks the proofs and that the generated code is current. Commit {d}/ (lake-manifest.json and {stateFile} too), {c.out}/, .gitattributes, .github/workflows/logic.yml, AGENTS.md, CLAUDE.md{if c.lang == "ts" then ", package.json" else ", bin/logic"}, .agents/skills/leanto/ and .claude/skills/leanto/.\n" ++
    "  Guide: https://github.com/jordw/leanto/blob/main/docs/guide.md\n"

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
    place c s!"{d}/bootstrap.sh" tBootstrap (exec := true)
    -- Starter example files are for new projects only: an existing
    -- project (any .lean already in the Lean dir, Specs/ or Proofs/)
    -- never gains a starter Specs/<Name>.lean naming rules it may not
    -- have, even when its root module is not called <Name>.
    let anyLean (sub : String) : IO Bool := do
      try
        let es ← (c.host / d / sub).readDir
        return es.any fun e => e.path.extension == some "lean"
      catch _ => return false
    let existing ← do pure ((← anyLean ".") || (← anyLean "Specs") || (← anyLean "Proofs"))
    if c.convention then
      place c s!"{d}/leanto.toml" (← c.render tLeantoToml)
      -- (with a new model only: a project may do without machines)
      let isNew := (← readIfExists (c.host / d / c.name / "Api.lean")).isNone
      placeSource c s!"{d}/{c.name}/Api.lean" (← c.render tModelApi)
      placeSource c s!"{d}/{c.name}/Spec.lean" (← c.render tModelSpec)
      placeSource c s!"{d}/{c.name}/Proof.lean" (← c.render tModelProof)
      if isNew then placeSource c s!"{d}/{c.name}/Machine.lean" (Leanto.ModelFiles.machineText c.name)
    else if existing then
      if (← readIfExists (c.host / d / s!"{c.name}.lean")).isSome then
        placeSource c s!"{d}/{c.name}.lean" (← c.render tRoot)
      else note "skipped" s!"{d}/{c.name}.lean (existing project: starter example is for new projects only)"
      if (← readIfExists (c.host / d / "Specs" / s!"{c.name}.lean")).isSome then
        placeSource c s!"{d}/Specs/{c.name}.lean" (← c.render tSpecs)
      else note "skipped" s!"{d}/Specs/{c.name}.lean (existing project: starter specs are for new projects only)"
      if (← readIfExists (c.host / d / "Proofs" / s!"{c.name}.lean")).isSome then
        placeSource c s!"{d}/Proofs/{c.name}.lean" (← c.render tProofs)
      else note "skipped" s!"{d}/Proofs/{c.name}.lean (existing project: starter proofs are for new projects only)"
    else
      placeSource c s!"{d}/{c.name}.lean" (← c.render tRoot)
      placeSource c s!"{d}/Specs/{c.name}.lean" (← c.render tSpecs)
      placeSource c s!"{d}/Proofs/{c.name}.lean" (← c.render tProofs)
    unless c.convention do
      placeSource c s!"{d}/proposals/README.md" (← c.render tProposalsReadme)
    for folder in [".agents", ".claude"] do
      place c s!"{folder}/skills/leanto/SKILL.md" (if c.convention then tSkill else tSkillSpecs)
      place c s!"{folder}/skills/leanto/lean.md" tSkillLean
    if c.lang == "ts" then packageJson c
    else place c "bin/logic" (← c.render (if c.convention then tBinLogicModels else tBinLogic)) (exec := true)
    -- a TypeScript project with no tsconfig.json gets `.ts` imports
    -- (`tsImportsFor`), which plain `tsc` rejects (TS5097) without one that
    -- allows them: write it, once (it is the project's from then on)
    if c.lang == "ts" && c.tsImports == "ts" && !(← (c.host / "tsconfig.json").pathExists) then
      placeSource c "tsconfig.json" tTsconfig
    gitattributes c
    place c ".github/workflows/logic.yml" (← c.render tWorkflow)
    agentsBlock c "AGENTS.md"
    agentsBlock c "CLAUDE.md"
    match c.lang with
    | "ts" => eslint c
    | "rb" => rubyLinters c
    | "py" => ruff c
    | "java" => javaBuild c
    | _ => pure ()
  let ((), r) ← work.run {}
  -- what to remember: this run's, and the earlier runs' for what it kept
  let keepOld (now old : Array (String × String)) :=
    now ++ old.filter fun (k, _) => !now.any (·.1 == k)
  let memory : Memory :=
    { options := c.options, hashes := keepOld r.hashes c.memory.hashes,
      snippets := keepOld r.snippets c.memory.snippets }
  let stateRel := s!"{d}/{stateFile}"
  let stateText := memory.toJson.pretty ++ "\n"
  let oldState ← readIfExists (c.host / stateRel)
  if oldState != some stateText then write (c.host / stateRel) stateText
  IO.println s!"leanto init in {c.host}:"
  for l in r.lines do IO.println l
  let st := if oldState.isNone then "created" else if oldState == some stateText then "unchanged" else "updated"
  IO.println s!"  {st.pushn ' ' (10 - st.length)}{stateRel}"
  -- a toolchain other than leanto's makes everything after this fail
  if let some tc ← readIfExists (c.host / d / "lean-toolchain") then
    if tc.trimAscii.toString != Leanto.Host.toolchain then
      IO.eprintln s!"\nleanto init: {d}/lean-toolchain says {tc.trimAscii.toString}, but leanto {Leanto.Host.version} needs {Leanto.Host.toolchain}"
      return 1
  -- an absolute path (written by an earlier run) builds on this machine only
  if let some p := (← readIfExists (c.host / d / "lakefile.toml")).bind requiredPath? then
    if p.startsWith "/" then
      IO.eprintln s!"leanto init: warning: lakefile.toml requires leanto from {p} (an absolute path of this machine): other machines and CI cannot build it; commit a git `rev` instead"
  let mut built := false
  if c.build then
    let gen := if c.lang == "ts" then c.genScript else "bin/logic gen"
    let check := if c.lang == "ts" then c.checkScript else "bin/logic check"
    unless (← runSh c "Build and generate" gen).isSome do
      IO.eprintln s!"\nleanto init: generating failed (above). Fix {d}/, then run `{c.gen}`."; return 1
    unless (← runSh c "Check the proofs" check).isSome do
      IO.eprintln s!"\nleanto init: `{c.check}` failed (above)."; return 1
    built := true
  let names ← if built then exportedNames c else pure []
  -- the example's names only while the rules are still the example
  let exampleFile := if c.convention then c.host / d / c.name / "Api.lean"
    else c.host / d / s!"{c.name}.lean"
  let exampleText ← if c.convention then c.render tModelApi else c.render tRoot
  let isExample := (← readIfExists exampleFile) == some exampleText
  let names := if isExample then [] else names
  IO.print (← nextSteps c built (if built && !isExample && names.isEmpty then ["…"] else names))
  if r.kept > 0 then
    IO.println s!"\n{r.kept} file(s) kept as they were (above): compare them with what init writes, or rerun with --force."
  return 0

end Leanto.Cli.Scaffold
