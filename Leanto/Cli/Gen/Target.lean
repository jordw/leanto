import Leanto.Cli.Main
import Leanto.Backend.Text
import Leanto.Backend.Module
import Leanto.Frontend.Deep
import Leanto.Backend.Idents
import Leanto.Backend.TypeScript.TSPrint

/-! What `leanto gen` asks of a language (`Target`), and what its options and the models that a module uses are. -/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Backend

/-- A dependency model for cross-model generation: the model and module whose
generated file this model's file imports, the public operations reached and
the types its signatures mention. -/
structure DepInfo where
  model : Name
  module : Name
  ops : List Name
  types : List Name
  deriving Repr

/-- Files, by their paths in a directory. -/
abbrev Files := List (String × String)

/-- What a printer gives. -/
structure Printing where
  /-- The module's own file is the first. -/
  files : Files
  /-- Each exported function's public name by its core name. -/
  pub : List PublicFn
  /-- What the module's own file is the text of. -/
  source : Source := .text
def Printing.of (p : Files × List PublicFn) : Printing := { files := p.1, pub := p.2 }

/-- What a module's generation gives for one language. -/
structure Output where
  /-- How many functions its program has: the exported ones, and what they call. -/
  size : Nat
  /-- The module's own file is the first. -/
  files : Files
  /-- The exported functions, by their Lean names. -/
  pub : List PublicFn
  /-- The type parameters that its types are declared with, by their Lean names: an option of one can take a second
  (Leanto/Backend/TypeParams.lean). -/
  params : List (String × List String) := []
  /-- What the module's own file is the text of. (The gen cache has the text alone: what is proved is what was just printed.) -/
  source : Source := .text

/-- The text of the module's own file. -/
def Output.text (r : Output) : Option String := r.files.head?.map (·.2)

-- (nested pairs: what the gen cache has always held)
instance : ToJson Output := ⟨fun r => toJson (r.size, r.files, r.pub.map fun p => (p.fn, p.name, p.passes), r.params)⟩
instance : FromJson Output := ⟨fun j => do
  let (size, files, pub, params) ← (fromJson? j : Except String (Nat × Files × List (String × String × List String) × List (String × List String)))
  return { size, files, params, pub := pub.map fun (fn, name, passes) => { fn, name, passes } }⟩

/-- What the files that use a module must know of the names in its file, for one language. -/
structure FileNames where
  /-- What the file calls each Lean function. -/
  fns : List (Name × String) := []
  /-- What each function there calls, by the file's names. -/
  calls : List (String × List String) := []
  /-- What no variable is called. -/
  used : List String := []
  /-- The types that it has in two forms, for the host and for the core. -/
  twoForms : List Name := []
  /-- The types that are no model's and that it has from another file, with that file's model and module. -/
  takes : List (Name × Name × Name) := []
  /-- What its types' parameters stand for. -/
  ways : TypeParams.Ways := []

/-- What a dependency module's generation produced, for checking its file on disk and naming its core layer. -/
structure DepBuild where
  module : Name
  /-- The model it is (for refusal messages). -/
  model : Name := .anonymous
  /-- One for each target, in their order. -/
  results : List Output
  /-- By the target's code. -/
  names : List (String × FileNames) := []
  /-- Its own dependencies' builds: gen compares the whole closure with disk. -/
  subs : List DepBuild := []

/-- The names in its file for the language `code`. -/
def DepBuild.namesIn (b : DepBuild) (code : String) : FileNames := (b.names.lookup code).getD {}

/-- Without the module `m`, here and further down. -/
partial def DepBuild.without (m : Name) (b : DepBuild) : DepBuild := { b with subs := (b.subs.filter (·.module != m)).map (·.without m) }

/-- With the files of the target at place `i` alone. -/
partial def DepBuild.only (i : Nat) (b : DepBuild) : DepBuild := { b with results := (b.results.drop i).take 1, subs := b.subs.map (·.only i) }

structure Opts where
  /-- write nothing: prove without the cache, and compare the files that are there (`leanto verify`) -/
  verify : Bool := false
  /-- with `verify`: have the proofs checked by others than Lean's kernel -/
  independent : Bool := false
  /-- where to write the proofs, and what they are of -/
  certificate : Option String := none
  /-- The name of the Go module that the packages are in. -/
  goModule : String := "leanto.gen"
  noGoMod : Bool := false
  rbNamespace : List String := []
  javaPackage : List String := []
  /-- `--crate-name`: the Rust crate's, in place of the one that the module's name gives. -/
  crateName : Option String := none
  /-- How TypeScript names the file it imports: `ts` (`./rt.ts`), `js` (`./rt.js`, for tsc emitting
  ES modules) or `bare` (`./rt`, for bundlers). -/
  tsImports : String := "ts"
  /-- `--emit-schema <file>`: also write the public interface as JSON there. -/
  emitSchema : Option String := none
  /-- `--compile`: the language's compiler reads the files before they are written. -/
  compile : Bool := false
  /-- `--proofs`, `--require-spec` and `--check`. -/
  contract : Leanto.Cli.ContractOptions := {}
  /-- Cross-model generation, set by `gen` itself (not an option): the
  dependency models this module uses and what their generation produced. -/
  deps : List DepInfo := []
  cross : List DepBuild := []
  /-- What the types of the dependencies are printed as before the text is pointed at their files, where another type here has the name
  (`namesApart`). -/
  called : List (Name × Name) := []

export Leanto.Backend (identChar applyReplaces)

/-- A file's text, for the proof about it. -/
structure Printed where
  text : String
  source : Source := .text
  /-- The module that it is the file of, by its parts. -/
  m : List String
  o : Opts
  cfg : ToJS.Cfg
  /-- What the theorems of the core are named after, and which of its checks languages share (`cfgKey`). -/
  base : Name
  key : Name
  st : St
  roots : List Name
  pubRoots : List Name
  /-- The exported functions' public names, by those in the core. -/
  pub : List (String × String)
  /-- The files that it calls. -/
  deps : List Text.Dep
  /-- Only compares the text with the program, and proves nothing. -/
  look : Bool := false

/-- A program that `--compile` runs, where the files are: the first of these that there is. -/
structure Compiler where
  cmds : List (String × List String)
  /-- It is done without if it isn't there. -/
  optional : Bool := false

/-- What reads a language's files for `--compile`: given their paths, and the files that it needs beside them. -/
structure Compile where
  run : List String → List Compiler
  beside : Opts → Files := fun _ => []
  /-- It runs beside the files' directory, which is called `generated` there. -/
  outside : Bool := false

/-- A language: all that `gen` asks of it. A question that has another answer in one language is a field here, not a comparison
with its `code` in `gen`. -/
structure Target where
  code : String
  name : String
  /-- The module that proves the language's operations. -/
  imports : Name
  /-- The modules that say what the language does, and how its text is read: what is trusted (docs/guide.md). -/
  trusted : List Name
  /-- What its type parameters can be called. -/
  params : TypeParams.Style := .blank
  forms : Bool := true
  /-- The names that no variable can have, where its printer doesn't write another for them. -/
  words : List String := []
  lang : Name
  ok : Name
  suffix : Name
  cfg : St → ToJS.Cfg := cfgOf
  /-- Languages with one `cfg` share its declarations, and the kernel's check that the program translates. -/
  cfgKey : Name := `js
  /-- The files for the module with these parts of its name, the runtime's among them, and each
  exported function's public name by its core name (what the printer computed for `--emit-schema`). -/
  files : Opts → List String → St → List Name → MetaM Printing
  /-- Proves the file's text: the functions with a theorem, and what of the file is not as the proofs say. -/
  prove : Printed → MetaM (List Name × List String)
  /-- The file may be without a host twin that the host has no need of, which has no theorem then. -/
  leavesOutTwins : Bool := false
  /-- For the files that call this one: the names that it has the core's functions under, and what no variable of it is called.
  The last argument is the exported functions' public names. -/
  names : Opts → List String → St → List Name → List String → MetaM (List (String × String) × List String)
  /-- How the file of the module `m` names that of `dm`: `refer o m dm`. -/
  refer : Opts → List String → List String → String
  /-- How the file of the module `m` imports that of `dm`, where its printer does (`links`). -/
  imported : Opts → List String → List String → String := refer
  /-- What is before a name of the dependency, where a file calls it. -/
  qualifier : Opts → DepInfo → String
  /-- What the file of this module can write before the name of a type of its own, where a constructor has that name (`applyReplaces`). -/
  ownPath : Opts → List String → String := fun _ _ => ""
  /-- The name of a public operation's core in its own file, by its public name and the file's text: the wrapped core when the file
  defines one, else the public name itself (host and core signatures agree). -/
  coreName : String → String → String
  /-- How a dependency's operation can be called in a file before its calls are pointed at the dependency's: the first that is there is it. -/
  callNames : String → List String := fun plain => [plain]
  /-- A type's variants have names of their own beside the type's. -/
  variantsNamed : Bool := false
  /-- So have the values of an enumeration. -/
  enumsNamed : Bool := true
  /-- Its printer names what other models' files have by itself: the text isn't pointed at them afterwards. -/
  links : Bool := false
  /-- Points a file beside the module's own at the dependencies' (`replacesFor`'s pairs, the file's path and its text). -/
  repoint : Opts → List String → List (String × String) → String → String → String := fun _ _ _ _ text => text
  /-- The public name that an exported function's plain name gives: the printer's own transform (what it hands `freeName`, before any
  renaming that would silently give one Lean name another's public name). -/
  publicName : String → String
  /-- The name that a type gives: the printer's own transform (`Schema.typeNames` reads the same functions). -/
  typeName : Name → String
  /-- What a type that has two forms, for the host and for the core, is called in the core's, by its name for the host. -/
  coreType : String → String := (· ++ "Core")
  /-- An option is the value or null, so that one of what can be null itself is in a box, and a type's parameter may have to stand for
  what an option of it holds (Leanto/Backend/TypeParams.lean). -/
  boxesOptions : Bool := true
  /-- Lean's `Except`, which is no model's, is declared in one file for all of them (`Leanto.Cli.Gen.ofAll`). Not where types are the same if what they
  hold is. -/
  oneExcept : Bool := true
  /-- The files that several modules in one directory share, for all of them. -/
  shared : Opts → Name → System.FilePath → Files → IO (Except String Files) := fun _ _ _ files => return .ok files
  /-- Why this language can't load what gen would write for the module `m`, or with these options. -/
  noModule : Opts → (m : List String) → Option String := fun _ _ => none
  /-- The language's own options: what the first argument, and those that belong to it, set, and the arguments after them. -/
  option : List String → Opts → Option (Opts × List String) := fun _ _ => none
  usage : String := ""
  /-- What `--compile` runs. -/
  compile : Compile
  /-- What its files do that can overflow the stack, besides the functions. -/
  stack : Leanto.Frontend.Deep.Stack := {}

def up (parts : List String) : String := String.join (parts.drop 1 |>.map fun _ => "../")
def path (parts : List String) : String := "/".intercalate parts

/-- An import alias from a model name's last component (`tail` + `Mod`). -/
def cleanModelAlias (s : String) : String :=
  let t := String.ofList (s.toList.filter fun c => c.isAlphanum)
  let t := if t.isEmpty then "B" else t
  (if t.front.isDigit then "B" ++ t else t) ++ "Mod"

/-- A relative path from directory `fromParts` to the file at `toParts`
(components joined by `/`, `..` for each level up past the common prefix). -/
def relParts (fromParts toParts : List String) : String :=
  let common := ((fromParts.zip toParts).takeWhile fun p => p.1 == p.2).length
  let ups := List.replicate (fromParts.length - common) ".."
  let down := (ups ++ toParts.drop common)
  if ups.isEmpty then "./" ++ "/".intercalate down else "/".intercalate down

/-- Whether `s` is somewhere in `text`. -/
def has (text s : String) : Bool := (text.splitOn s).length > 1

/-- The files that the module `m`'s calls, for the proof about its text: `i` is the language's place in the builds. -/
partial def Target.deps (t : Target) (o : Opts) (i : Nat) (m : List String) (bs : List DepBuild) : List Text.Dep := bs.filterMap fun b => do
  let dm := b.module.components.map toString
  let r ← b.results[i]?
  let text ← r.text
  let names := b.namesIn t.code
  return .mk (t.refer o m dm) text names.fns names.calls names.used (t.deps o i dm b.subs) [] r.source

/-- The functions' names in the file that a printer's `world` is of, and what else no variable is called. -/
def namesOf (world : Option Check.World) (used : Check.World → List String) : List (String × String) × List String :=
  ((world.map (·.fns)).getD [], (world.map used).getD [])

end Leanto.Cli.Gen
