import Leanto.Cli.Main
import Leanto.Cli.SameCode
import Leanto.Cli.Certificate
import Leanto.Backend.TypeScript.TextProof
import Leanto.Backend.TypeScript.Runtime
import Leanto.Backend.Go.GoText
import Leanto.Backend.Ruby.RbText
import Leanto.Backend.Ruby.RbSig
import Leanto.Backend.Python.PyText
import Leanto.Backend.Java.JavaText
import Leanto.Backend.Rust.RustText
import Leanto.Frontend.HostTwin
import Leanto.Schema.Schema

/-!
# `leanto gen <Module> --to <language> --out <dir>`, proved

Every `@[leanto]` function of the module, and of the modules it imports, is translated and proved from
Lean to the language; only then is anything written. A function that can't be proved is an error, with
its place and why. There is one file for the module, and the runtime.
-/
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

/-- What a dependency module's generation produced (per target, its files and
public names), for checking its file on disk and naming its core layer. -/
structure DepBuild where
  module : Name
  /-- The model it is (for refusal messages). -/
  model : Name := .anonymous
  results : List (Nat × List (String × String) × List (String × String × List String))
  /-- By target: the names that its file has the Lean functions under, what each function there calls, and what no variable is called. -/
  names : List (String × List (Name × String) × List (String × List String) × List String) := []
  /-- Its own dependencies' builds: gen compares the whole closure with disk. -/
  subs : List DepBuild := []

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
  /-- How TypeScript names the file it imports: `ts` (`./rt.ts`), `js` (`./rt.js`, for tsc emitting
  ES modules) or `bare` (`./rt`, for bundlers). -/
  tsImports : String := "ts"
  /-- `--emit-schema <file>`: also write the public interface as JSON there. -/
  emitSchema : Option String := none
  /-- `--proofs`, `--explored`, `--require-spec` and `--check`. -/
  contract : Leanto.Cli.ContractOptions := {}
  /-- Cross-model generation, set by `gen` itself (not an option): the
  dependency models this module uses and what their generation produced. -/
  deps : List DepInfo := []
  cross : List DepBuild := []

/-- What the files of one language are. -/
structure Target where
  code : String
  name : String
  /-- The module that proves the language's operations. -/
  imports : Name
  forms : Bool := true
  lang : Name
  ok : Name
  suffix : Name
  cfg : St → ToJS.Cfg := TypeScript.cfgOf
  /-- Languages with one `cfg` share its declarations, and the kernel's check that the program translates. -/
  cfgKey : Name := `js
  /-- The files for the module with these parts of its name, the runtime's among them, and each
  exported function's public name by its core name (what the printer computed for `--emit-schema`). -/
  files : Opts → List String → St → List Name → MetaM (List (String × String) × List (String × String × List String))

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

def tsExt (o : Opts) : String := match o.tsImports with | "js" => ".js" | "bare" => "" | _ => ".ts"
/-- How the TypeScript file of the module `m` names the runtime. -/
def tsRt (o : Opts) (m : List String) : String := (if m.length > 1 then up m else "./") ++ "rt" ++ tsExt o
/-- How the TypeScript file of the module `m` names that of `dm`. -/
def tsImport (o : Opts) (m dm : List String) : String := relParts m.dropLast (dm.dropLast ++ [dm.getLastD "x" ++ tsExt o])
/-- The TypeScript files that the module `m`'s imports, for the proof about its text: `i` is the language's place in the builds. -/
partial def tsDeps (o : Opts) (i : Nat) (m : List String) (bs : List DepBuild) : List TypeScript.Dep := bs.filterMap fun b => do
  let dm := b.module.components.map toString
  let (_, text) ← (← b.results[i]?).2.1.head?
  let (ns, cs, _) := (b.names.lookup "ts").getD ([], [], [])
  return .mk (tsImport o m dm) text ns cs (tsDeps o i dm b.subs)

/-- The modules that a crate's file names, by their paths. -/
def rsPath (m : List String) : List String := "crate" :: m.map (fun s => Rust.safe (Ruby.snake s))
partial def rsDeps (i : Nat) (bs : List DepBuild) : List Text.Dep := bs.filterMap fun b => do
  let (_, text) ← (← b.results[i]?).2.1.head?
  let (ns, cs, used) := (b.names.lookup "rs").getD ([], [], [])
  return .mk (Rust.joined (rsPath (b.module.components.map toString))) text ns cs used (rsDeps i b.subs)

/-- The package that the file of the module `m` is. -/
def goPackage (o : Opts) (m : List String) : String := s!"{o.goModule}/{path (m.map fun s => s.toLower.replace "_" "")}"
partial def goDeps (o : Opts) (i : Nat) (bs : List DepBuild) : List Text.Dep := bs.filterMap fun b => do
  let (_, text) ← (← b.results[i]?).2.1.head?
  let (ns, cs, used) := (b.names.lookup "go").getD ([], [], [])
  return .mk (goPackage o (b.module.components.map toString)) text ns cs used (goDeps o i b.subs)

/-- The modules that a Python file names, by their paths. -/
def pyPath (m : List String) : String := ".".intercalate (m.map fun s => Python.safe (Ruby.snake s))
partial def pyDeps (i : Nat) (bs : List DepBuild) : List Text.Dep := bs.filterMap fun b => do
  let (_, text) ← (← b.results[i]?).2.1.head?
  let (ns, cs, used) := (b.names.lookup "py").getD ([], [], [])
  return .mk (pyPath (b.module.components.map toString)) text ns cs used (pyDeps i b.subs)

/-- The Ruby files that a file loads, by their paths. -/
def rbPath (m : List String) : String := "/".intercalate (m.map Ruby.snake)
partial def rbDeps (i : Nat) (bs : List DepBuild) : List Text.Dep := bs.filterMap fun b => do
  let (_, text) ← (← b.results[i]?).2.1.head?
  let (ns, cs, used) := (b.names.lookup "rb").getD ([], [], [])
  return .mk (rbPath (b.module.components.map toString)) text ns cs used (rbDeps i b.subs)

/-- A Java file's package and its class. -/
def javaPath (o : Opts) (m : List String) : List String × String :=
  let package := o.javaPackage ++ m.dropLast.map fun s => Java.safe s.toLower
  (if package.isEmpty then ["gen"] else package, Java.typeName (m.getLastD "Generated"))
def javaClass (o : Opts) (m : List String) : String := let (p, c) := javaPath o m; ".".intercalate (p ++ [c])
/-- The Java files that a file calls, by their classes. -/
partial def javaDeps (o : Opts) (i : Nat) (bs : List DepBuild) : List Text.Dep := bs.filterMap fun b => do
  let (_, text) ← (← b.results[i]?).2.1.head?
  let (ns, cs, used) := (b.names.lookup "java").getD ([], [], [])
  return .mk (javaClass o (b.module.components.map toString)) text ns cs used (javaDeps o i b.subs)

/-- The languages whose file's text is proved: the kernel compares it with the trees that the proofs are about. -/
def proved : List String := ["ts", "rs", "go", "py", "rb", "java"]

def ts : Target where
  code := "ts"; name := "TypeScript"; imports := `Leanto.Backend.TypeScript.TextProof; lang := ``Leanto.Verification.jsLang; ok := ``Leanto.Verification.ToJS.jsOK; suffix := `typescript
  files o m st roots := do
    let rt := tsRt o m
    let (text, pub) ← TypeScript.moduleText st roots rt
    let depImports := st.deps.map fun (model, dm) =>
      let dparts := dm.components.map toString
      let alias := cleanModelAlias ((model.components.map toString).getLastD "B")
      s!"import * as {alias} from \"{tsImport o m dparts}\";\n"
    let text := String.join depImports ++ text
    return ([(path m ++ ".ts", "// Generated by leanto. Do not edit.\n" ++ text), ("rt.ts", TypeScript.rtText)], pub)

def go : Target where
  code := "go"; name := "Go"; imports := `Leanto.Backend.Go.GoText; forms := false; lang := ``Leanto.Backend.Go.goLang; ok := ``Leanto.Backend.Go.goOK; suffix := `golang; cfg := Go.cfgOf; cfgKey := `go
  files o m st roots := do
    let m := m.map fun s => s.toLower.replace "_" ""
    let p := m.getLastD "x"
    let p := if Go.reserved.contains p || p == "main" || p == "rt" then p ++ "_" else p
    let (text, pub) ← Go.moduleText st roots p o.goModule
    let depImports := st.deps.map fun (model, dm) =>
      let alias := Ruby.snake ((model.components.map toString).getLastD "B") ++ "api"
      s!"import {alias} \"{goPackage o (dm.components.map toString)}\""
    let text := if depImports.isEmpty then text else
      let ls := text.splitOn "\n"
      let idx := (ls.findIdx? fun l => l.startsWith "package ").getD 0
      "\n".intercalate (ls.take (idx + 1) ++ depImports ++ ls.drop (idx + 1))
    return ([(path (m ++ [p]) ++ ".go", text), ("rt/rt.go", include_str "../Backend/Go/rt/rt.go"),
      ("rt/num.go", include_str "../Backend/Go/rt/num.go"), ("rt/chars.go", include_str "../Backend/Go/rt/chars.go")] ++
      if o.noGoMod then [] else [("go.mod", s!"module {o.goModule}\n\ngo 1.23\n")], pub)

def rb : Target where
  code := "rb"; name := "Ruby"; imports := `Leanto.Backend.Ruby.RbText; lang := ``Leanto.Backend.Ruby.rbLang; ok := ``Leanto.Backend.Ruby.rbOK; suffix := `ruby
  files o m st roots := do
    let mod := "::".intercalate (o.rbNamespace ++ m.map Ruby.constant)
    let (text, pub) ← Ruby.moduleTexts st roots mod (up m ++ "rt")
    let depImports := st.deps.map fun (_, dm) =>
      let rel := relParts (m.map Ruby.snake).dropLast ((dm.components.map toString).map Ruby.snake)
      s!"require_relative \"{rel}\""
    let text := if depImports.isEmpty then text else
      "\n".intercalate ((text.splitOn "\n").take 1 ++ depImports ++ (text.splitOn "\n").drop 1)
    let p := path (m.map Ruby.snake)
    return ([(p ++ ".rb", text), ("rt.rb", include_str "../Backend/Ruby/rt.rb"),
      ("sig/" ++ p ++ ".rbs", ← Ruby.moduleSig st roots mod pub), ("sig/rt.rbs", include_str "../Backend/Ruby/rt.rbs")],
      pub.map fun (f, n) => (f.name, n, List.replicate f.sig.1.length "value"))

def py : Target where
  code := "py"; name := "Python"; imports := `Leanto.Backend.Python.PyText; lang := ``Leanto.Backend.Python.pyLang; ok := ``Leanto.Backend.Python.pyOK; suffix := `python
  files _ m st roots := do
    let m := m.map (Python.safe ∘ Ruby.snake)
    let packages := (List.range m.length).map fun n => (path (m.take n ++ ["__init__.py"]), "")
    let (text, pub) ← Python.moduleText st roots (String.join (m.map fun _ => "."))
    let depImports := st.deps.map fun (model, dm) =>
      let bm := (dm.components.map toString).map (Python.safe ∘ Ruby.snake)
      let fromPkg := m.dropLast
      let toPkg := bm.dropLast
      let common := ((fromPkg.zip toPkg).takeWhile fun p => p.1 == p.2).length
      let dots := String.ofList (List.replicate (fromPkg.length - common + 1) '.')
      let alias := "_" ++ Ruby.snake ((model.components.map toString).getLastD "B")
      let pkgpath := ".".intercalate (toPkg.drop common)
      s!"from {dots}{if pkgpath.isEmpty then "" else pkgpath} import {bm.getLastD "x"} as {alias}\n"
    let text := if depImports.isEmpty then text else
      let ls := text.splitOn "\n"
      let pos := ((ls.findIdx? (fun l => l.startsWith "from __future__")).map (· + 1)).getD 0
      "\n".intercalate (ls.take pos ++ depImports ++ ls.drop pos)
    return ([(path m ++ ".py", text), ("rt.py", include_str "../Backend/Python/rt.py"), ("py.typed", "")] ++ packages, pub)

def java : Target where
  code := "java"; name := "Java"; imports := `Leanto.Backend.Java.JavaText; lang := ``Leanto.Backend.Java.javaLang; ok := ``Leanto.Backend.Java.javaOK; suffix := `java
  files o m st roots := do
    let (package, outer) := javaPath o m
    let (text, pub) ← Java.moduleText st roots outer (".".intercalate package)
    return ([(path (package ++ [outer]) ++ ".java", text), ("leanto/Rt.java", include_str "../Backend/Java/Rt.java")], pub)

/-- `pub mod a { pub mod b; }` for the source files `src/a/b.rs`. -/
partial def rustMods (ps : List (List String)) : String :=
  " ".intercalate <| ((ps.filterMap (·.head?)).eraseDups.mergeSort (· ≤ ·)).map fun p =>
    let inside := (ps.filter (·.head? == some p)).map (·.drop 1) |>.filter (!·.isEmpty)
    s!"pub mod {p}" ++ if inside.isEmpty then ";" else s!" \{ {rustMods inside} }"

/-- The files that several modules in one directory share, for all of them: the crate names its modules, and keeps its name. -/
def shared (t : Target) (mod : Name) (out : System.FilePath) (files : List (String × String)) : IO (Except String (List (String × String))) := do
  if t.code != "rs" then return .ok files
  let listed := (← Leanto.Cli.readManifest out).toList.filterMap fun (p, os) => if os.any (· != mod.toString) then some p else none
  let parts (p : String) : Option (List String) :=
    if p.startsWith "src/" && p.endsWith ".rs" && !["src/lib.rs", "src/rt.rs", "src/num.rs"].contains p then some (((p.drop 4).dropEnd 3).toString.splitOn "/") else none
  let mods := ((files.map (·.1) ++ listed).filterMap parts).eraseDups
  for a in mods do for b in mods do
    if a != b && a.isPrefixOf b then
      return .error s!"Rust has no place for both {"::".intercalate a} and {"::".intercalate b} in one crate: give one of them another --out"
  let cargo := out / "Cargo.toml"
  let name? ← if listed.contains "Cargo.toml" && (← cargo.pathExists) then do
      pure ((← IO.FS.lines cargo).toList.find? (·.startsWith "name = "))
    else pure none
  return .ok <| files.map fun (p, text) =>
    if p == "src/lib.rs" then (p, s!"// Generated by leanto. Do not edit.\nmod num;\npub mod rt;\n{(rustMods mods).replace "; pub" ";\npub" |>.replace "} pub" "}\npub"}\n")
    else if p == "Cargo.toml" then (p, "\n".intercalate ((text.splitOn "\n").map fun l => if l.startsWith "name = " then name?.getD l else l))
    else (p, text)

def rust : Target where
  code := "rs"; name := "Rust"; imports := `Leanto.Backend.Rust.RustText; lang := ``Leanto.Backend.Rust.rustLang; ok := ``Leanto.Backend.Rust.rustOK; suffix := `rust; cfg := Rust.cfgOf; cfgKey := `rust
  files _ m st roots := do
    let m := m.map (Rust.safe ∘ Ruby.snake)
    let mods := m.foldr (fun p inside => s!"pub mod {p}" ++ if inside.isEmpty then ";" else s!" \{ {inside} }") ""
    let (text, pub) ← Rust.moduleText st roots
    return ([("src/" ++ path m ++ ".rs", text),
      ("src/lib.rs", s!"// Generated by leanto. Do not edit.\nmod num;\npub mod rt;\n{mods}\n"),
      ("src/rt.rs", include_str "../Backend/Rust/rt.rs"), ("src/num.rs", include_str "../Backend/Rust/num.rs"),
      ("Cargo.toml", s!"# Generated by leanto. Do not edit.\n[package]\nname = \"{m.getLastD "generated"}\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n\n[dependencies]\n# the version that the tests run with: the arithmetic is its\nnum-bigint = \"=0.5.1\"\nnum-integer = \"0.1.47\"\nnum-traits = \"0.2.19\"\n")], pub)

def targets : List Target := [ts, go, rb, py, java, rust]

/-- The dependencies of `mod` (for `roots`): other models whose public
operations the roots reach, or whose types their signatures mention. One per
model: a model's generated file is the gen of a module of it that declares
`@[leanto]` functions (its whole public API, whichever of them), so a type
declared in a sibling file with no functions (`Owner/Types.lean`) comes
through that file, never through its own. -/
def computeDeps (mod : Name) (roots : List Name) : MetaM (List DepInfo) := do
  let env ← getEnv
  let own := Leanto.targetModel mod
  let reached ← Leanto.Schema.reachConsts roots
  let moduleOf (n : Name) : Name :=
    ((env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?).getD n
  -- a type is not an operation, tagged `@[leanto]` or not: it comes through
  -- its model's file, never makes a module of types that file
  let isType (n : Name) : Bool := match env.find? n with
    | some (.inductInfo _) => true
    | _ => false
  let mut ops : List (Name × Name) := []
  for c in reached do
    match Leanto.declModel env c with
    | some m => if m != own && Leanto.isPublic env c && !isType c then ops := (m, c) :: ops
    | none => pure ()
  let sigTypes (r : Name) : MetaM (Array Name) := do
    forallTelescope (← getConstInfo r).type fun xs res => do
      let mut acc : Array Name := #[]
      for x in xs do
        let t ← inferType x
        unless (← isProp t) || t.isSort do acc ← TypeScript.userTypes t acc
      return ← TypeScript.userTypes res acc
  let mut tys : List (Name × Name × Name) := []
  for r in roots do
    for ty in ← sigTypes r do
      match (Leanto.declModel env ty : Option Name) with
      | some mm => if mm != own then tys := (mm, ty, r) :: tys
      | none => pure ()
  let models := ((ops.map (·.1)) ++ (tys.map (·.1))).eraseDups
  let exported := Leanto.exportedDecls env
  let mut out : List DepInfo := []
  for m in models do
    let mine := exported.toList.filter fun n => Leanto.declModel env n == some m && !isType n
    let opMods := ((ops.filter (·.1 == m)).map fun x => moduleOf x.2).eraseDups
    let mods := (mine.map moduleOf).eraseDups
    let pick (l : List Name) : Option Name := (l.toArray.qsort Name.lt)[0]?
    let some depMod := (pick opMods).orElse fun _ => pick mods
      | let (_, ty, r) := (tys.find? (·.1 == m)).get!
        throwError "{r} mentions {ty}, of model {m} ({Leanto.modelWhy mod m}), but {m} exports no `@[leanto]` function, so it has no generated file to take {ty} from: export a function of {m} that mentions {ty}"
    -- every type taken from m must be in m's file: its exports' signatures reach it
    let mut carried : Array Name := #[]
    for n in mine do
      if ← isProp (← getConstInfo n).type then continue
      carried ← (do return carried ++ (← sigTypes n)) <|> pure carried
    for (mm, ty, r) in tys do
      if mm == m && !carried.contains ty then
        throwError "{r} mentions {ty}, of model {m} ({Leanto.modelWhy mod m}), but no `@[leanto]` function of {m} mentions it, so {m}'s generated file ({depMod}) does not carry it: export a function of {m} that mentions {ty}"
    let depOps := ((ops.filter (·.1 == m)).map (·.2)).eraseDups
    let depTys := ((tys.filter (·.1 == m)).map (·.2.1)).eraseDups
    let info : DepInfo := ⟨m, depMod, depOps, depTys⟩
    out := out ++ [info]
  return out

/-- The characters of an identifier. -/
def identChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- `cs` up to and including the end of the string, character or template
literal that `close` ends (`cs` starts just after its opening quote), with
backslash escapes; the rest after it. -/
partial def skipQuoted (close : Char) (escapes : Bool) : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | '\\' :: c :: rest, acc => if escapes then skipQuoted close escapes rest (c :: '\\' :: acc)
      else if '\\' == close then (('\\' :: acc).reverse, c :: rest)
      else skipQuoted close escapes (c :: rest) ('\\' :: acc)
  | c :: rest, acc => if c == close then ((c :: acc).reverse, rest) else skipQuoted close escapes rest (c :: acc)

/-- `cs` up to the end of the line (not included), and the rest. -/
def skipLine (cs : List Char) : List Char × List Char :=
  (cs.takeWhile (· != '\n'), cs.dropWhile (· != '\n'))

/-- `cs` through the closing `*/`, and the rest (`cs` starts after `/*`). -/
partial def skipBlock : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | '*' :: '/' :: rest, acc => (('/' :: '*' :: acc).reverse, rest)
  | c :: rest, acc => skipBlock rest (c :: acc)

/-- Rewrite the identifiers of generated `code` text that `reps` names (an
identifier token equal to a key, not right after `.` or `:`, so neither a
member nor a path segment), in one pass. Strings, character and template
literals and comments are copied unchanged: a Lean string that spells a
dependency's name is data, and must reach the output as Lean has it. -/
partial def rewriteIdents (code : String) (reps : Std.HashMap String String) :
    List Char → Option Char → List Char → List Char
  | [], _, acc => acc.reverse
  | cs@(c :: rest), prev, acc =>
    let slashComments := ["ts", "go", "rs", "java"].contains code
    let hashComments := ["py", "rb"].contains code
    let emit (lit rest' : List Char) : List Char :=
      rewriteIdents code reps rest' (lit.getLast?.orElse fun _ => prev) (lit.reverse ++ acc)
    match cs with
    | '/' :: '/' :: _ => if slashComments then let (l, r) := skipLine cs; emit l r else rewriteIdents code reps rest (some c) (c :: acc)
    | '/' :: '*' :: more => if slashComments then let (l, r) := skipBlock more ['*', '/']; emit l r else rewriteIdents code reps rest (some c) (c :: acc)
    | '#' :: _ => if hashComments then let (l, r) := skipLine cs; emit l r else rewriteIdents code reps rest (some c) (c :: acc)
    | '"' :: '"' :: '"' :: more =>
      if code == "py" then
        -- a triple-quoted string (a docstring): through the next `"""`
        let rec go : List Char → List Char → List Char × List Char
          | [], a => (a.reverse, [])
          | '"' :: '"' :: '"' :: r, a => (('"' :: '"' :: '"' :: a).reverse, r)
          | x :: r, a => go r (x :: a)
        let (l, r) := go more ['"', '"', '"']; emit l r
      else let (l, r) := skipQuoted '"' true rest ['"']; emit l r
    | '"' :: _ => let (l, r) := skipQuoted '"' true rest ['"']; emit l r
    | '`' :: _ =>
      if code == "ts" || code == "go" then let (l, r) := skipQuoted '`' (code == "ts") rest ['`']; emit l r
      else rewriteIdents code reps rest (some c) (c :: acc)
    | '\'' :: _ =>
      -- py/rb/ts strings; a Rust, Java or Go character literal (`'a'`,
      -- `'\n'`); otherwise (a Rust lifetime) the quote alone
      let isLit := ["py", "rb", "ts"].contains code || (match rest with
        | '\\' :: _ => true
        | _ :: '\'' :: _ => true
        | _ => false)
      if isLit then let (l, r) := skipQuoted '\'' true rest ['\'']; emit l r
      else rewriteIdents code reps rest (some c) (c :: acc)
    | _ =>
      if identChar c && !(prev.map identChar).getD false then
        let w := cs.takeWhile identChar
        let after := cs.drop w.length
        let word := String.ofList w
        let member := prev == some '.' || prev == some ':'
        match (if member || c.isDigit then none else reps[word]?) with
        | some r => rewriteIdents code reps after (r.toList.getLast?) (r.toList.reverse ++ acc)
        | none => rewriteIdents code reps after (w.getLast?) (w.reverse ++ acc)
      else rewriteIdents code reps rest (some c) (c :: acc)

/-- `text` with each occurrence of `path` that ends an identifier (the next
character is not an identifier character) replaced by `repl`. -/
partial def replacePath (text path repl : String) : String :=
  let p := path.toList
  let rec go : List Char → List Char → List Char
    | [], acc => acc.reverse
    | cs@(c :: rest), acc =>
      if cs.take p.length == p && !((cs.drop p.length).head?.map identChar).getD false then
        go (cs.drop p.length) (repl.toList.reverse ++ acc)
      else go rest (c :: acc)
  if p.isEmpty then text else String.ofList (go text.toList [])

/-- Apply (identifier, replacement) pairs to generated `code` text, tokens
only (`rewriteIdents`). -/
def applyReplaces (code text : String) (reps : List (String × String)) : String :=
  if reps.isEmpty then text
  else String.ofList (rewriteIdents code (Std.HashMap.ofList reps) text.toList none [])

/-- The alias/prefix a dependency's names carry in `code`'s file. -/
def qualPrefix (code : String) (o : Opts) (dep : DepInfo) : String :=
  let dm := dep.module.components.map toString
  let last := (dep.model.components.map toString).getLastD "B"
  match code with
  | "ts" => s!"{cleanModelAlias last}."
  | "py" => s!"_{Ruby.snake last}."
  | "rb" => "::" ++ "::".intercalate (o.rbNamespace ++ dm.map Ruby.constant) ++ "::"
  | "go" => s!"{Ruby.snake last}api."
  | "java" =>
    let pkg := o.javaPackage ++ dm.dropLast.map fun s => Java.safe s.toLower
    let pkg := if pkg.isEmpty then ["gen"] else pkg
    ".".intercalate pkg ++ "." ++ Java.typeName (dm.getLastD "Api") ++ "."
  | _ => "::".intercalate (rsPath dm) ++ "::"

/-- The core name of a public operation in its own model's file (per
language): the wrapped core (`totalCore`, `_total_core`, `unchecked_total`,
`TotalCore`, `totalUnchecked`, `total_core`) when the file defines one, else
the public name itself (host and core signatures agree). -/
def coreNameFor (code : String) (pub depText : String) : String :=
  let has (s : String) : Bool := (depText.splitOn s).length > 1
  match code with
  | "ts" => if has s!"function {pub}Core(" then pub ++ "Core" else pub
  | "py" => if has s!"def _{Ruby.snake pub}_core(" then "_" ++ Ruby.snake pub ++ "_core" else pub
  | "rb" => if has s!"def unchecked_{pub}(" then "unchecked_" ++ pub else pub
  | "go" => if has s!"func {pub}Core(" then pub ++ "Core" else pub
  | "java" => if has s!"{pub}Unchecked(" then pub ++ "Unchecked" else pub
  | _ => if has s!"fn {Ruby.snake pub}_core(" then Ruby.snake pub ++ "_core" else pub

/-- How a dependency's operation is named at call sites in this model's file
before cross-model rewriting (per language candidates, first found wins). -/
def aSideNames (code : String) (plain : String) : List String :=
  match code with
  | "py" => ["_" ++ Ruby.snake plain, plain]
  | "go" => [Go.uncap (Go.camel plain), plain]
  | "rs" => [Ruby.snake plain, plain]
  | _ => [plain]

/-- A string field of a JSON object. -/
def objStr (j : Lean.Json) (k : String) : Option String :=
  match j.getObjVal? k with | .ok (.str s) => some s | _ => none

/-- The (word, replacement) pairs that point this model's file at its
dependencies' core layers and types, for target index `idx`. -/
def replacesFor (t : Target) (o : Opts) (st : St) (idx : Nat) (mainText : String) :
    List (String × String) := Id.run do
  let mut reps : List (String × String) := []
  for dep in o.deps do
    let pfx := qualPrefix t.code o dep
    let depBuild := o.cross.find? (·.module == dep.module)
    let depText : String := match depBuild.bind fun b => b.results[idx]? with
      | some r => ((r.2.1.head?).map (·.2)).getD ""
      | none => ""
    let depPubs : List (String × String × List String) := match depBuild.bind fun b => b.results[idx]? with
      | some r => r.2.2
      | none => []
    for op in dep.ops do
      let plain := (st.plain.toList.find? (·.1 == op)).map (·.2)
      let pub := (depPubs.lookup op.toString).map (·.1)
      match plain, pub with
      | some pl, some pb =>
        let core := coreNameFor t.code pb depText
        match (aSideNames t.code pl).find? (fun cand => (mainText.splitOn (cand ++ "(")).length > 1) with
        | some cand => reps := reps ++ [(cand, pfx ++ core)]
        | none => pure ()
      | _, _ => pure ()
    for ty in dep.types do
      match objStr (Leanto.Schema.typeNames [t.code] ty) t.code with
      | some host =>
        if (mainText.splitOn host).length > 1 then reps := reps ++ [(host, pfx ++ host)]
        if (mainText.splitOn (host ++ "Core")).length > 1 then reps := reps ++ [(host ++ "Core", pfx ++ host ++ "Core")]
      | none => pure ()
    if t.code == "go" || t.code == "py" then
      for ty in dep.types do
        match st.types.find? (·.lean.isAppOf ty) with
        | some ti =>
          let shapeEnum := ti.ctors.all (fun c => c.2.isEmpty)
          for (cn, _) in ti.ctors do
            match objStr (Leanto.Schema.variantNames [t.code] ty shapeEnum cn) t.code with
            | some v => if (mainText.splitOn v).length > 1 then reps := reps ++ [(v, pfx ++ v)]
            | none => pure ()
        | none => pure ()
  return reps

/-- Point a generated main file at its dependencies: rewrite calls to their
core functions and mentions of their (host and core) types to the imported
names. The dependency's own file carries those definitions. -/
def transformFiles (t : Target) (o : Opts) (st : St) (mod : Name) (idx : Nat)
    (files : List (String × String)) : List (String × String) :=
  let mainText := ((files.head?).map (·.2)).getD ""
  let reps := replacesFor t o st idx mainText
  files.zipIdx.map fun ((path, text), i) =>
    if t.code == "rb" && path.endsWith ".rbs" then
      -- RBS names every type by its full path under this model's own
      -- namespace (`::…::A::Api::Decision`): a dependency's type is that
      -- path with its own namespace instead. A signature file holds types
      -- only, so the whole path is the token.
      let own := "::" ++ "::".intercalate (o.rbNamespace ++ (mod.components.map toString).map Ruby.constant) ++ "::"
      (path, reps.foldl (fun acc (w, r) => if r.startsWith "::" then replacePath acc (own ++ w) r else acc) text)
    else if i == 0 then
      (path, applyReplaces t.code text reps)
    else (path, text)

/-- `Module.lean:line` of a declaration. -/
def place (n : Name) : CoreM String := do
  let env ← getEnv
  let some m := (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i]? | return ""
  let file := path (m.components.map (·.toString)) ++ ".lean"
  let some r ← findDeclarationRanges? n | return s!"{file}: "
  return s!"{file}:{r.range.pos.line}:{r.range.pos.column + 1}: "

/-- The spelling a root's plain name takes as its public name in `code`: the
printer's own transform (the base it hands `freeName`, before any renaming
that would silently give one Lean name another's public name). -/
def publicSpelling (code plain : String) : String :=
  match code with
  | "ts" => plain
  | "py" => Python.safe plain
  | "rb" => Ruby.fieldName plain
  | "go" => Go.exported plain
  | "java" => Java.safe plain
  | _ => Rust.safe plain

/-- The spelling of a type `c` in `code`: the printer's own type transform
(`Schema.typeNames` reads the same functions). -/
def typeSpelling (code : String) (c : Name) : String :=
  match code with
  | "ts" => TypeScript.dataTypeName c
  | "rb" => Ruby.typeName c.getString!
  | "py" => Python.typeName c.getString!
  | "go" => Go.exported c.getString!
  | "java" => Java.typeName c.getString!
  | _ => Rust.typeName c.getString!

/-- Refuse a per-language name collision among the exported functions or
among the types: two Lean names that differ can spell one public name in a
language (`fooBar` and `foo_bar` are both `foo_bar` in Python),
and a printer's silent renaming would leave that name reaching the wrong
function. Host-twin types are left out: a type and its twin print under
one spelling and the core under the other, by design. -/
def checkNameCollisions (t : Target) (st : St) (roots : List Name)
    (twinTypes : List (Name × Name)) : MetaM Unit := do
  let mut seen : List (String × Name) := []
  for r in roots do
    let some plain := st.plain.find? r | continue
    let sp := publicSpelling t.code plain
    match seen.find? (·.1 == sp) with
    | some (_, other) =>
      throwError "{← place other}{other} and {← place r}{r}: exported functions are both called {sp} in {t.name}; rename one of them, so one name cannot reach the wrong function"
    | none => seen := seen ++ [(sp, r)]
  let twinHeads := twinTypes.flatMap fun (a, b) => [a, b]
  let mut seenTypes : List (String × Name) := []
  let mut heads : List Name := []
  for ti in st.types.toList do
    let some c := ti.lean.getAppFn.constName? | continue
    if heads.contains c || twinHeads.contains c || st.omitTypes.contains c ||
        Leanto.Schema.builtin c then continue
    heads := heads ++ [c]
    let sp := typeSpelling t.code c
    match seenTypes.find? (·.1 == sp) with
    | some (_, other) =>
      throwError "{← place other}{other} and {← place c}{c}: types are both called {sp} in {t.name}; rename one of them, so one name cannot mean two types"
    | none => seenTypes := seenTypes ++ [(sp, c)]

/-- Translate `roots` together, write the text, and prove each of them, for each target. The
translation, and its proof, depend only on whether the language has `forms`: targets that agree
share them, and targets with one `cfgKey` share the kernel's check that the program translates. -/
def build (ts : List Target) (o : Opts) (mod : Name) (roots : List Name) (notes : List (Name × List String) := [])
    (twinOf : List (Name × Name) := []) (twinTypes : List (Name × Name) := [])
    (names : Option (IO.Ref (List (String × List (Name × String) × List (String × List String) × List String))) := none) (prove := true) (kept : Option (IO.Ref (List (String × List Name) × Option Environment)) := none) :
    MetaM (List (Nat × List (String × String) × List (String × String × List String))) := do
  let pubRoots := roots
  let roots := roots ++ twinOf.map (·.2)
  let mut cores : List (Bool × St × Name) := []
  let mut out := []
  for t in ts do
    let (st, base) ← match cores.find? (·.1 == t.forms) with
      | some (_, st, base) => pure (st, base)
      | none => do
        let t0 ← IO.monoMsNow
        progress s!"translating {roots.length} functions (and what they call)..."
        let st := { ← translateAll roots t.forms with notes }
        -- cross-model: omit what a dependency model owns (its file carries
        -- it, exported as its core layer; this file imports that file)
        let env ← getEnv
        let depModels := o.deps.map (·.model)
        let bPlains : List String := st.plain.toList.filterMap fun (lean, plain) =>
          match Leanto.declModel env lean with
          | some mm => if depModels.contains mm && Leanto.isPublic env lean then some plain else none
          | none => none
        let rootPlains : List String :=
          (roots.filterMap fun r => (st.plain.toList.find? (fun x => x.1 == r)).map (·.2)).eraseDups
        let mut reach : List String := rootPlains
        let mut frontier := rootPlains
        while !frontier.isEmpty do
          let mut next : List String := []
          for n in frontier do
            match st.fns.toList.find? (·.name == n) with
            | some fn =>
              for c in callsOf fn.code do
                unless reach.contains c do
                  reach := reach ++ [c]
                  unless bPlains.contains c do next := next ++ [c]
            | none => pure ()
          frontier := next
        let omitFns := (st.fns.toList.map (·.name)).filter (fun n => !reach.contains n || bPlains.contains n)
        let omitTypes : List Name := st.types.toList.filterMap fun ti =>
          match ti.lean.getAppFn.constName? with
          | some c => match Leanto.declModel env c with
            | some mm => if depModels.contains mm then some c else none
            | none => none
          | none => none
        let twins : List (String × String) := twinOf.filterMap fun (f, tw) =>
          match st.plain.find? f, st.plain.find? tw with
          | some pf, some pt => some (pf, pt)
          | _, _ => none
        let tt : List Name := twinTypes.map (·.1)
        -- a dependency's type is omitted, and so is its twin (the dependency's file has both)
        let omitTypes := omitTypes ++ twinTypes.filterMap fun (o, tw) => if omitTypes.contains o then some tw else none
        let st := { st with omitFns, omitTypes, twins, twinTypes := tt, deps := o.deps.map (fun d => (d.model, d.module)) }
        let t1 ← IO.monoMsNow
        smallLog s!"translated in {t1 - t0} ms"
        progress s!"translated in {secs (t1 - t0)}; proving to the core..."
        let base := `leanto ++ (if t.forms then `core else `coreStatements) ++ mod
        if prove then proveAll base st false
        smallLog s!"proved to the core in {(← IO.monoMsNow) - t1} ms"
        progress s!"proved to the core in {secs ((← IO.monoMsNow) - t1)}" 
        pure (st, base)
    cores := (t.forms, st, base) :: cores
    checkNameCollisions t st pubRoots twinTypes
    let t2 ← IO.monoMsNow
    if proved.contains t.code then
      if let f :: _ := TypeScript.untwinned st (let (ts, ms) := TypeScript.boundary st pubRoots; TypeScript.coreRenames st pubRoots ts ms) then
        throwError "{f}: its lists can't be converted for the host with a proof (Leanto/Frontend/HostTwin.lean says for which types they can)"
    let (files, pub) ← t.files o (mod.components.map (·.toString)) st pubRoots
    let files := if o.deps.isEmpty then files else
      transformFiles t o st mod ((ts.findIdx? (·.code == t.code)).getD 0) files
    -- the public names by the Lean function they are the code of (`st.plain`)
    let pub := pub.filterMap fun (n, p, ps) => (st.plain.toList.find? (·.2 == n)).map fun (l, _) => (l.toString, p, ps)
    let t3 ← IO.monoMsNow
    smallLog s!"printed {t.name} in {t3 - t2} ms"
    progress s!"proving to {t.name}..."
    if !prove then
      out := out ++ [(st.fns.size, files, pub)]
      continue
    -- (before the theorems about the tree: they use that the whole program translates, which this check works out as well)
    if proved.contains t.code then
      let t4 ← IO.monoMsNow
      let some (_, text) := files.head? | throwError "no file"
      let i := (ts.findIdx? (·.code == t.code)).getD 0
      let m := mod.components.map (·.toString)
      if let some r := names then
        let (ns, used) ← if t.code == "ts" then pure (TypeScript.fileNames st pubRoots, [])
          else if t.code == "go" then do
            let w := (← Go.worldOf st pubRoots)
            pure (((w.map (·.fns)).getD []).filter fun (f, _) => !st.omitFns.contains f, (w.map (·.used)).getD [])
          else if t.code == "py" then do
            let w := (← Python.worldOf st pubRoots)
            pure (((w.map (·.fns)).getD []).filter fun (f, _) => !st.omitFns.contains f, (w.map (Python.usedIn · (pub.map fun (_, p, _) => ("", p)))).getD [])
          else if t.code == "rb" then do
            let w := (← Ruby.worldOf st pubRoots)
            pure (((w.map (·.fns)).getD []).filter fun (f, _) => !st.omitFns.contains f, (w.map (Ruby.usedIn · (pub.map fun (_, p, _) => ("", p)))).getD [])
          else if t.code == "java" then do
            let w := (← Java.worldOf st pubRoots (javaPath o m).2)
            pure (((w.map (·.fns)).getD []).filter fun (f, _) => !st.omitFns.contains f, (w.map (Java.usedIn · (pub.map fun (_, p, _) => ("", p)))).getD [])
          else do
          let fns := ((← Rust.worldOf st pubRoots).map (·.fns)).getD []
          pure (fns.filter fun (f, _) => !st.omitFns.contains f, Rust.keywords ++ fns.map (·.2))
        r.modify ((t.code, ns.filterMap fun (f, n) => (st.plain.toList.find? (·.2 == f)).map fun (l, _) => (l, n),
          ns.filterMap (fun (f, n) => (st.fns.toList.find? (·.name == f)).map fun g => (n, (callsOf g.code).map fun c => (ns.lookup c).getD c)), used) :: ·)
      let names := pub.filterMap fun (l, n, _) => (st.plain.toList.find? (·.1.toString == l)).map fun (_, f) => (f, n)
      let (thms, not) ← if t.code == "ts" then TypeScript.proveText text (t.cfg st) base st roots pubRoots (key := t.cfgKey) (deps := tsDeps o i m o.cross) (rt := tsRt o m)
        else if t.code == "go" then Go.proveText text (t.cfg st) base st roots pubRoots names (key := t.cfgKey) (deps := goDeps o i o.cross) (runtime := o.goModule ++ "/rt")
        else if t.code == "py" then Python.proveText text (t.cfg st) base st roots pubRoots names (key := t.cfgKey) (deps := pyDeps i o.cross) (at_ := pyPath m)
        else if t.code == "rb" then Ruby.proveText text (t.cfg st) base st roots pubRoots names (key := t.cfgKey) (deps := rbDeps i o.cross) (at_ := rbPath m)
        else if t.code == "java" then Java.proveText text (t.cfg st) base st roots pubRoots names (key := t.cfgKey) (deps := javaDeps o i o.cross) (at_ := javaClass o m)
        else Rust.proveText text (t.cfg st) base st roots pubRoots names (key := t.cfgKey) (deps := rsDeps i o.cross)
      smallLog s!"proved {thms.length} of {roots.length} functions to the file's text in {(← IO.monoMsNow) - t4} ms; not covered: {", ".intercalate not}"
      let not := not ++ (pubRoots.filter fun r => !(pub.any (·.1 == r.toString))).map (s!"{·}, which isn't exported")
      -- a function that isn't as the proofs say is no code to hand out
      unless not.isEmpty && (t.code == "go" || thms.length == roots.length) do
        throwError "the file isn't what was proved: {", ".intercalate not}"
      if let some k := kept then k.modify fun (l, e) => (l ++ [(t.code, thms)], e)
    let thms ← TypeScript.proveLang t.lang t.ok t.suffix (t.cfg st) base st roots (key := t.cfgKey)
    smallLog s!"proved to {t.name} in {(← IO.monoMsNow) - t3} ms"
    progress s!"proved to {t.name} in {secs ((← IO.monoMsNow) - t3)}" 
    unless thms.length == roots.length do throwError "{roots.length} functions but {thms.length} theorems"
    out := out ++ [(st.fns.size, files, pub)]
  if let some k := kept then let env ← getEnv; k.modify fun (l, _) => (l, some env)
  return out

/-- The roots with a function-typed parameter (a callback). -/
def callbackRoots (env : Environment) (roots : List Name) : IO (List Name) := do
  let mut out := []
  for r in roots do
    match ← run1 env (do
      let t ← Lean.Meta.inferType (← Lean.Meta.mkConstWithFreshMVarLevels r)
      Lean.Meta.forallTelescope t fun xs _ => xs.anyM fun x => do
        let t ← Lean.Meta.whnf (← Lean.Meta.inferType x)
        return t.isForall && !(← Lean.Meta.isProp t)) with
    | .ok true => out := out ++ [r]
    | _ => pure ()
  return out

/-- `mod`'s own model's root functions (what its gen exports). -/
def rootsOf (env : Environment) (mod : Name) : IO (List Name) :=
  (Leanto.ownExportedDecls env mod).toList.filterM fun n => do
    let isType ← run1 env do forallTelescope (← inferType (← mkConstWithFreshMVarLevels n)) fun _ r => return r.isSort
    return !(isType matches .ok true)

/-- Generate a dependency model (recursively, with its own dependencies
transformed), for the comparison `gen` makes and the core names it exports. -/
partial def buildDep (targets : List (Target × System.FilePath)) (o : Opts)
    (env : Environment) (dep : DepInfo) : IO (Except String DepBuild) := do
  let dRoots ← rootsOf env dep.module
  let subDeps ← match ← run1 env (computeDeps dep.module dRoots) with
    | .ok d => pure d
    | .error e => return .error e
  let mut subBuilds : List DepBuild := []
  for sd in subDeps do
    match ← buildDep targets o env sd with
    | .ok b => subBuilds := subBuilds ++ [b]
    | .error e => return .error e
  let (twEnv, twinOf, twinTypes) ← match ← Leanto.Frontend.HostTwin.make env dep.module dRoots run1 runCommands with
    | .ok r => pure r
    | .error e => return .error e
  let names ← IO.mkRef []
  match ← run1 twEnv (build (targets.map (·.1)) { o with deps := subDeps, cross := subBuilds }
      dep.module dRoots [] twinOf twinTypes (names := some names)) with
  | .ok results => return .ok { module := dep.module, model := dep.model, results, names := ← names.get, subs := subBuilds }
  | .error e => return .error e

/-- What a caller must know that the generated signature does not say: the hypotheses that `f` takes, and
the types among its arguments' that have a proof in them. -/
def required (f : Name) : MetaM (Array String × Array String) := do
  let line (e : Expr) : MetaM String := do
    return " ".intercalate (((← ppExpr e).pretty.replace "\n" " ").splitOn " " |>.filter (· != ""))
  forallTelescope (← getConstInfo f).type fun xs _ => do
    let mut hyps := #[]
    let mut types := #[]
    for x in xs do
      let t ← inferType x
      if ← isProp t then hyps := hyps.push s!"{(← x.fvarId!.getUserName).eraseMacroScopes} : {← line t}"; continue
      let mut found := #[]
      for c in (← TypeScript.userTypes t #[]) do
        let .inductInfo iv ← getConstInfo c | continue
        for k in iv.ctors do
          let ps ← forallTelescope (← getConstInfo k).type fun ys _ => do
            (← ys.filterM fun y => do isProp (← inferType y)).mapM fun y => do
              return s!"{(← y.fvarId!.getUserName).eraseMacroScopes} : {← line (← inferType y)}"
          unless ps.isEmpty do found := found.push s!"{c} ({"; ".intercalate ps.toList})"
      unless found.isEmpty do types := types.push s!"`{← x.fvarId!.getUserName}`: {", ".intercalate found.toList}"
    return (hyps, types)

/-- Whether this gen leaves out the kernel's check of its proofs (Leanto/Core/Kernel.lean). -/
def unchecked : IO Bool := return (← IO.getEnv "LEANTO_KERNEL") == some "skip"
/-- What the contract says about the code itself. -/
def translated : IO String := return if ← unchecked
  then "NOT checked by Lean's kernel (LEANTO_KERNEL=skip); generate this file again without it"
  else "proved, from the Lean definition to this code; the runtime's operations are tested against Lean"

/-- The contract of each of `roots`, from the specs and their proofs, or the exit code. -/
unsafe def contracts (env : Environment) (mod : Name) (roots : List Name) (o : Leanto.Cli.ContractOptions) :
    IO (Except UInt32 (List (Name × List String) × List Leanto.Schema.Guarantee)) := do
  if o.proofs.isEmpty then return .ok ([], [])
  let mut fns : Array (Name × String) := #[]
  for r in roots do
    let source := match ← run1 env (findDeclarationRanges? r) with
      | .ok (some d) => s!"{path (mod.components.map (·.toString))}.lean:{d.range.pos.line}"
      | _ => ""
    fns := fns.push (r, source)
  match ← Leanto.Cli.contractsFor mod fns o with
  | .error c => return .error c
  | .ok (cs, docs) =>
    let mut out := []
    let mut all := #[]
    let mut guarantees : List Leanto.Schema.Guarantee := []
    let says ← translated
    for c in cs do
      for s in c.specs.filter (·.position == .result) do
        guarantees := guarantees ++ [⟨c.fn, s.name, docs.getD s.name "", s.statusText,
          s.status == .testedOnly⟩]
      let c := c
      let (hyps, types) ← match ← run1 env (required c.fn.toName) with
        | .ok r => pure r
        | .error e => IO.eprintln s!"error: {c.fn}: {e}"; return .error 1
      let c := { c with notChecked := hyps ++ c.notChecked, refinedTypes := types }
      all := all.push c
      out := out ++ [(c.fn.toName, Leanto.Contract.contractLinesOf c (translation := says))]
    -- the model's folder (`Placement`, or `tests/fixtures/small/Fixtures/Models/B`): the
    -- fix line names its Spec.lean and Proof.lean
    let hint := "/".intercalate ((Leanto.targetModel mod).components.map toString)
    if let some e := Leanto.Cli.requireSpecError all o hint then IO.eprintln e; return .error 1
    return .ok (out, guarantees)

/-- Error text for users: no internal names (`Nat.brecOn✝`, `casesOn`,
matcher internals) -- say the construct in the user's terms instead. -/
def userError (s : String) : String :=
  s.replace "brecOn✝" "recursion"
   |>.replace "WellFounded.fix" "recursion"
   |>.replace "_unsafeDbg_" "the dump"
   |>.replace "✝" ""
   |>.replace "casesOn" "match"

/-!
## The gen cache

A gen's proved output depends only on what it reads: the leanto binary (the
translator, the printers and the bundled runtimes, all compiled in), the Lean
toolchain, the compiled modules it imports (each `.olean`, as Lake's
`.olean.hash` names it), those its `--proofs` modules import (the contracts in
the comments come from them) and its options. No other module of the project is
in the key, so changing one model does not prove another again. `leanto gen` keeps what a successful
proof was about under a hash of those, in `.lake/leanto-gen-cache/`, and a gen with the same hash
doesn't prove again. It does translate and print again, which takes little, and an entry counts only if
it holds what that gives, to the byte: what is written never comes from the cache, and an entry that was
changed, or is of other code, is proved again. (That a gen which proved it wrote the entry is taken from
the directory: who can write there can say so, of the code that gen makes.) Not cached:
`--check` and `--explored` (they read files the key does not cover).
`LEANTO_GEN_CACHE=0` turns it off. A gen with `LEANTO_KERNEL=skip` (bin/test's default) has keys of
its own, so it never serves a gen the kernel checks.
-/

/-- What a proof produced: per target, the functions proved and the files; and what the summary
line counts. -/
structure Cached where
  /-- Per target: the translated functions, the files, and each exported function's public
  name by its Lean name (what `--emit-schema` reads, on a cache hit too). -/
  results : List (Nat × List (String × String) × List (String × String × List String))
  roots : Nat
  /-- The `--proofs` guarantees `--emit-schema` reports (cached with the proof). -/
  guarantees : List Leanto.Schema.Guarantee := []
  deriving Lean.ToJson, Lean.FromJson

/-- `LEANTO_GEN_CACHE_DIR`, or the project's `.lake/leanto-gen-cache`. Projects may share one: the
key holds everything a gen reads, so a gen in another project with the same inputs is the same. -/
def cacheDir : IO System.FilePath := do
  return (← IO.getEnv "LEANTO_GEN_CACHE_DIR").map System.FilePath.mk |>.getD (".lake" / "leanto-gen-cache")

/-- A path's one spelling, for comparing two: absolute, each link followed where it stands
(a dangling one too: its target may be what gen is about to write), `.` dropped and `..`
taken from the directory reached so far, as the OS does; on a case-insensitive file system
(macOS by default) in lower case, a guess that errs towards refusing. -/
partial def samePath (p : String) : IO String := do
  let cwd ← IO.currentDir
  let comps (s : String) : List String := (s.splitOn "/").filter (· != "")
  -- `done`: the resolved directories so far; `todo`: what is left; `hops`: links followed
  let rec go (done : List String) (todo : List String) (hops : Nat) : IO (List String) := do
    match todo with
    | [] => return done
    | "." :: r => go done r hops
    | ".." :: r => go done.dropLast r hops
    | c :: r =>
      let here : System.FilePath := "/" ++ "/".intercalate (done ++ [c])
      let link ← try pure ((← here.symlinkMetadata).type == .symlink) catch _ => pure false
      if !link || hops > 40 then go (done ++ [c]) r hops else
      let out ← IO.Process.output { cmd := "readlink", args := #[here.toString] }
      let target := String.ofList (out.stdout.toList.reverse.dropWhile (· == (Char.ofNat 10))).reverse
      if out.exitCode != 0 || target.isEmpty then go (done ++ [c]) r hops
      else if target.startsWith "/" then go [] (comps target ++ r) (hops + 1)
      else go done (comps target ++ r) (hops + 1)
  let start := if p.startsWith "/" then comps p else comps cwd.toString ++ comps p
  let s := "/" ++ "/".intercalate (← go [] start 0)
  return if System.Platform.isOSX then s.toLower else s

/-- A compiled module's hash: what Lake's `.olean.hash` says, else the `.olean`'s own bytes. -/
def oleanHash (f : System.FilePath) : IO String :=
  try IO.FS.readFile (f.toString ++ ".hash") catch _ => pure (toString (← IO.FS.readBinFile f).hash)

/-- The cache key: a hash of everything a gen reads (above), or none if this gen is not cached. -/
def cacheKey (sysroot : System.FilePath) (env : Environment) (mod : Name) (args : List String) (o : Opts) :
    IO (Option String) := do
  if o.verify || o.certificate.isSome || (← IO.getEnv "LEANTO_GEN_CACHE") == some "0" then return none
  -- a gen whose kernel checks were skipped (LEANTO_KERNEL=skip) is kept under keys of its own: it
  -- is served only to another such gen, never to one the kernel checks
  let kernel := (← IO.getEnv "LEANTO_KERNEL").getD "check"
  if o.contract.checkBlocks || !o.contract.explored.isEmpty then return none
  let exe ← IO.FS.readBinFile (← IO.appPath)
  -- the contracts in the comments come from the specs and proofs (`--proofs`), which the code does
  -- not import: brought up to date with their sources first, as `contractsFor` does before it
  -- imports them, so the key never names an older build of them
  let root := (← Leanto.Cli.rootRef.get).getD "."
  let some proofMods ← (try some <$> o.contract.proofs.toArray.flatMapM (Leanto.Cli.expandModule root) catch _ => pure none)
    | return none
  unless proofMods.isEmpty do Leanto.Cli.refreshBuild sysroot (#[mod] ++ proofMods)
  let mut a : UInt64 := mixHash exe.hash exe.size.toUInt64
  let mut b : UInt64 := mixHash (hash Lean.githash) (hash (kernel :: toString mod :: args))
  -- which modules are listed, not only what they hold: only a listed module's specs count
  b := mixHash b (hash proofMods.toList)
  -- what the gen imported and what `contractsFor` will: those modules and all they import,
  -- directly or not
  let mut seen : NameSet := {}
  let mut stack : Array Name := proofMods ++ env.header.moduleNames
  while let some m := stack.back? do
    stack := stack.pop
    if seen.contains m then continue
    seen := seen.insert m
    let some f ← (try some <$> findOLean m catch _ => pure none) | return none
    if f.toString.startsWith sysroot.toString then continue
    unless ← f.pathExists do return none
    -- a module in Lean's module system keeps its proofs and positions in files beside its `.olean`
    for g in [f, f.addExtension "server", f.addExtension "private"] do
      if g != f && !(← g.pathExists) then continue
      let h ← oleanHash g
      a := mixHash a (hash (m, h))
      b := mixHash (hash (h, m)) b
    let (data, _) ← readModuleData f
    stack := stack ++ data.imports.map (·.module)
  return some s!"{a}-{b}"

/-- The inductive types `t` mentions, transitively through constructors'
field types (a public type with a private field exposes the private type). -/
partial def sigTypes (t : Expr) (seen : Array Name := #[]) : MetaM (Array Name) := do
  let mut out := seen
  for c in t.getUsedConstants do
    unless out.contains c do
      out := out.push c
      let some (.inductInfo iv) := (← getEnv).find? c | continue
      for cn in iv.ctors do
        let ct ← inferType (← mkConstWithFreshMVarLevels cn)
        out ← forallTelescope ct fun ys _ => do
          let mut acc := out
          for y in ys do acc ← sigTypes (← inferType y) acc
          return acc
  return out

/-- No private type in a public signature: each public root's parameters and
result (transitively) must not mention a `@[leanto private]` or Lean-private
type. The refusal names the function and the type. -/
def checkPublicSigs (env : Environment) (roots : List Name) : IO (Except String Unit) :=
  run1 env do
    for r in roots do
      unless Leanto.isPublic (← getEnv) r do continue
      let bad ← forallTelescope (← getConstInfo r).type fun xs res => do
        let mut tys : Array Name := #[]
        for x in xs do
          let t ← inferType x
          unless (← isProp t) || t.isSort do tys ← sigTypes t tys
        tys ← sigTypes res tys
        let env ← getEnv
        return tys.find? fun c =>
          (match env.find? c with | some (.inductInfo _) => true | _ => false) &&
            (Leanto.leantoAttr.getParam? env c == some true || isPrivateName c)
      match bad with
      | some c => throwError "{r}: its public signature mentions {c}, a private type (@[leanto private] or Lean-private): a public operation cannot expose a private type; make the type public or keep it out of the signature"
      | none => pure ()

/-- Generate `mod` for each target into its directory; what they share is done once. -/
unsafe def gen (targets : List (Target × System.FilePath)) (mod : Name) (o : Opts) (args : List String := []) : IO UInt32 := do
  let some (t, _) := targets.head? | return 2
  let (sysroot, sp) ← Leanto.Host.setup (← Leanto.Cli.rootRef.get)
  initSearchPath sysroot sp
  Leanto.Cli.refreshBuild sysroot #[mod]
  if o.contract.checkBlocks then
    if !o.contract.explored.isEmpty && (← Leanto.Cli.staleRecords o.contract) then return 1
  let env ← importModules (#[{ module := mod }] ++
    (targets.map fun (t, _) => ({ module := t.imports } : Import)).toArray) {} (trustLevel := 0) (loadExts := true)
  -- only this model's own tagged declarations: gen of A does not export
  -- B's operations just because A imports B (models, item 1)
  let roots ← rootsOf env mod
  if roots.isEmpty then
    IO.eprintln s!"error: {mod}: no function has `@[leanto]`"; return 1
  match ← checkPublicSigs env roots with
  | .ok () => pure ()
  | .error e => IO.eprintln s!"error: {mod}: {userError e}"; return 1
  -- cross-model (item 7): generate each dependency model here, and check
  -- that the file in --out is exactly what this run generates for it --
  -- A's proof still covers B's code, and A's output refers to B's file
  -- instead of repeating it, which is sound only for that file. A missing
  -- or differing file is refused, by name, before anything is written.
  let deps ← match ← run1 env (computeDeps mod roots) with
    | .ok d => pure d
    | .error e => IO.eprintln s!"error: {mod}: {userError e}"; return 1
  let mut depBuilds : List DepBuild := []
  for dep in deps do
    match ← buildDep targets o env dep with
    | .ok b => depBuilds := depBuilds ++ [b]
    | .error e => IO.eprintln s!"error: {mod}: {dep.module}: {userError e}"; return 1
  -- every model A's output reaches, directly or through another model: a
  -- stale file anywhere in the chain would leave A's proof about code that
  -- is not on disk
  let mut allBuilds : List DepBuild := []
  let mut todo := depBuilds
  while true do
    match todo with
    | [] => break
    | b :: rest =>
      todo := rest
      unless allBuilds.any (·.module == b.module) do
        allBuilds := allBuilds ++ [b]
        todo := todo ++ b.subs
  for b in allBuilds do
    for ((t, out), r) in targets.zip b.results do
      match r.2.1.head? with
      | none => pure ()
      | some (path, text) =>
        let f := out / path
        match ← try IO.FS.readFile f catch _ => pure "" with
        | disk =>
          if SameCode.key t.code disk != SameCode.key t.code text then
            let why := Leanto.modelWhy b.module b.model
            if disk.isEmpty && !(← f.pathExists) then
              IO.eprintln s!"error: {mod}: depends on {b.module} ({why}), but {f} is missing: generate {b.module} into {out} first (same --out, same options)"
            else
              IO.eprintln s!"error: {mod}: depends on {b.module} ({why}), but {f} differs from what this leanto generates for {b.module}: regenerate {b.module} into {out} (same --out, same options)"
            return 1
  -- asking for a schema is in the key, where its file's path was: an entry proved without
  -- one is never served to a gen that emits the schema, and the same schema is written
  -- wherever this gen names, on a hit too (from the cached public names)
  -- (only the path after `--emit-schema`: another argument may be the same word)
  let rec schemaless : List String → List String
    | "--emit-schema" :: _ :: r => "--emit-schema" :: schemaless r
    | a :: r => a :: schemaless r
    | [] => []
  let key ← cacheKey sysroot env mod (schemaless args) o
  let dir ← cacheDir
  let file := key.map fun k => dir / (k ++ ".json")
  let hit : Option Cached ← match file with
    | some f => do
      if !(← f.pathExists) then pure none else
      match (Lean.Json.parse (← IO.FS.readFile f)).bind (Lean.FromJson.fromJson? : Lean.Json → Except String Cached) with
      | .ok c => pure (some c)
      | .error _ => pure none
    | none => pure none
  let (notes, guarantees) ← match ← contracts env mod roots o.contract with
    | .ok r => pure r
    | .error c => return c
  let (twEnv, twinOf, twinTypes) ← match ← Leanto.Frontend.HostTwin.make env mod roots run1 runCommands with
    | .ok r => pure r
    | .error e => IO.eprintln s!"error: {mod}: {userError e}"; return 1
  let hit ← match hit with
    | none => pure none
    | some c =>
      match ← run1 twEnv (build (targets.map (·.1)) { o with deps, cross := depBuilds } mod roots notes twinOf twinTypes (prove := false)) with
      | .ok results =>
        let now : Cached := ⟨results, roots.length, guarantees⟩
        if (Lean.ToJson.toJson now).compress == (Lean.ToJson.toJson c).compress then pure (some now) else
          IO.eprintln "leanto: the gen cache holds something else than what was proved; proving again"
          pure none
      | .error _ => pure none
  let kept ← IO.mkRef ([], none)
  let fresh : Except UInt32 (Cached × Option String) ← match hit with
    | some c => pure (.ok (c, none))
    | none => do
      match ← run1 twEnv (build (targets.map (·.1)) { o with deps, cross := depBuilds } mod roots notes twinOf twinTypes (kept := some kept)) with
      | .ok results =>
        let c : Cached := ⟨results, roots.length, guarantees⟩
        pure (.ok (c, some "store"))
      | .error e =>
        -- which of them it is
        let mut bad := 0
        for r in roots do
          if let .error e ← run1 twEnv (build [t] { o with deps, cross := depBuilds } mod [r] notes (twinOf.filter (·.1 == r)) twinTypes) then
            bad := bad + 1
            let at_ := match ← run1 env (place r) with | .ok p => p | .error _ => ""
            IO.eprintln s!"{at_}error: {r}: {userError e}"
        if bad == 0 then IO.eprintln s!"error: {mod}: {userError e}"
        else IO.eprintln s!"leanto: {mod}: {roots.length - bad} of {roots.length} functions proved from Lean to {t.name}; nothing written"
        pure (.error 1)
  match fresh with
  | .error c => return c
  | .ok (c, store) =>
    if hit.isSome then
      IO.eprintln "leanto: proved before on these exact inputs (the gen cache, .lake/leanto-gen-cache)"
    if let (some "store", some f) := (store, file) then
      try
        IO.FS.createDirAll dir
        -- a temporary file of this process's own, then a rename: gens sharing the directory
        -- never see half a file
        let tmp := f.toString ++ s!".{← IO.Process.getPID}.tmp"
        IO.FS.writeFile tmp (Lean.ToJson.toJson c).compress
        IO.FS.rename tmp f
      catch _ => pure ()
    let results := c.results
    let unchecked := if ← unchecked then "; NOT checked by Lean's kernel (LEANTO_KERNEL=skip)" else ""
    -- a dependency's other files (a signature, a package's `__init__.py`): this gen writes them too, or they are as it would
    for b in allBuilds do
      for (((t, out), r), (_, mine, _)) in (targets.zip b.results).zip results do
        for (path, text) in r.2.1.drop 1 do
          unless mine.any (·.1 == path) do
            let disk ← try IO.FS.readFile (out / path) catch _ => pure "(missing)"
            if SameCode.key t.code disk != SameCode.key t.code text then
              IO.eprintln s!"error: {mod}: depends on {b.module} ({Leanto.modelWhy b.module b.model}), but {out / path} is missing or differs from what this leanto generates for {b.module}: regenerate {b.module} into {out} (same --out, same options)"
              return 1
    -- the schema, worked out before anything is written (on a cache hit too, from the
    -- public names the printers recorded in `results` and the module's own signatures)
    let schema : Option String ← match o.emitSchema with
      | none => pure none
      | some _ =>
        let pubs := (targets.map (fun (t, _) => t.code)).zip (results.map (·.2.2))
        -- the schema has no type for a callback
        let cbRoots ← callbackRoots env roots
        unless cbRoots.isEmpty do
          IO.println s!"note: {", ".intercalate (cbRoots.map (·.toString))}: takes a function as a parameter, so it is left out of the schema"
        match ← run1 env (Leanto.Schema.schemaText mod (roots.filter (!cbRoots.contains ·)) pubs c.guarantees) with
        | .ok s => pure (some s)
        | .error e => IO.eprintln s!"error: {mod}: {userError e}"; return 1
    -- Nothing is written unless every target was proved. Targets that
    -- share an --out are merged and written once: writing them in turn
    -- would let each writeOut treat the previous target's files (same
    -- owner, not in its own file list) as stale and delete them.
    let mut byOut : Array (System.FilePath × List (String × String)) := #[]
    let mut proved : List String := []
    for ((t, out), (n, files, _)) in targets.zip results do
      if o.contract.checkBlocks then
        let c ← Leanto.Cli.checkBlocksIn out files.toArray (owner := mod.toString)
        if c != 0 then return c
        continue
      let files ← match ← shared t mod out files with
        | .ok fs => pure fs
        | .error e => IO.eprintln s!"error: {mod}: {userError e}"; return 1
      proved := proved ++ [s!"leanto: {mod}: {c.roots} of {c.roots} functions proved from Lean to {t.name} ({n} with what they call){unchecked}"]
      match byOut.findIdx? (·.1 == out) with
      | some i =>
        let (o, acc) := byOut[i]!
        let mut acc := acc
        for (path, contents) in files do
          match acc.find? (·.1 == path) with
          | some (_, kept) =>
            if kept != contents then
              IO.eprintln s!"error: {mod}: targets writing to {o} disagree on {path} (the same file with different contents); give them different --out directories"
              return 1
          | none => acc := acc ++ [(path, contents)]
        byOut := byOut.set! i (o, acc)
      | none => byOut := byOut.push (out, files)
    -- the schema is written last: a path that is one of the generated files, or a
    -- manifest, would replace it (the same file by another spelling, a `..` or a link, too)
    if let some f := o.emitSchema then
      let s ← samePath f
      for (out, files) in byOut do
        for p in files.map (·.1) ++ [Leanto.Cli.manifestName] do
          if s == (← samePath (out / p).toString) then
            IO.eprintln s!"error: {mod}: --emit-schema {f} is {out / p}, which gen writes: give the schema a path of its own"
            return 1
    if o.verify then
      let mut bad := 0
      for (out, files) in byOut do
        for (path, text) in files do
          let f := out / path
          let why ← try pure (if (← IO.FS.readBinFile f) == text.toUTF8 then none else some "isn't what was proved") catch _ => pure (some "can't be read")
          if let some why := why then bad := bad + 1; IO.eprintln s!"error: {mod}: {f} {why}"
        -- what an earlier gen of the module left there is no part of what was proved
        for (p, owners) in ← Leanto.Cli.readManifest out do
          if owners.contains mod.toString && !files.any (·.1 == p) then
            bad := bad + 1; IO.eprintln s!"error: {mod}: {out / p} is listed as generated from it, and isn't"
      if let (some f, some s) := (o.emitSchema, schema) then
        unless (← try IO.FS.readBinFile f catch _ => pure .empty) == s.toUTF8 do
          bad := bad + 1; IO.eprintln s!"error: {mod}: the schema {f} isn't the one of what was proved"
      if bad != 0 then
        IO.eprintln s!"leanto verify: {mod}: {bad} file(s) differ; nothing was written. Generate again with the same options, or find out who changed them"
        return 1
      if o.independent then
        progress "checking the proofs with con-ron and nanoda..."
        let (thms, some proofs) ← kept.get | IO.eprintln s!"error: {mod}: the proofs weren't kept"; return 1
        let want := (thms.flatMap (·.2)).eraseDups
        if thms.length != targets.length || thms.any (·.2.isEmpty) then IO.eprintln s!"error: {mod}: a language has no theorem"; return 1
        let tmp ← IO.FS.createTempDir
        let no ← try
            Certificate.saveProofs proofs tmp
            Certificate.independent sysroot (← searchPathRef.get) tmp want
          catch e => pure (some e.toString)
        IO.FS.removeDirAll tmp
        if let some no := no then IO.eprintln s!"error: {mod}: {no}"; return 1
        IO.println s!"leanto verify: {mod}: con-ron and nanoda, which have none of the code of Lean's kernel, accept the {want.length} theorems about the files and all that they rest on"
      for line in proved do IO.eprintln line
      IO.println s!"leanto verify: {mod}: proved again without the cache, by Lean's kernel, and the {(byOut.toList.map (·.2.length)).sum} files on disk are what was proved, to the byte; nothing was written"
      return 0
    progress "writing generated code..."
    for (out, files) in byOut do
      try
        Leanto.Cli.writeOut out files.toArray (owner := mod.toString)
      catch e =>
        -- a refusal (a file leanto did not write at a generated path, a
        -- target that is not a regular file) is the user's to act on, not
        -- an uncaught exception: name it and exit 1, nothing written yet
        IO.eprintln s!"error: {mod}: {userError e.toString}"; return 1
    if let some d := o.certificate then
      let (thms, some proofs) ← kept.get | IO.eprintln s!"error: {mod}: the proofs weren't kept"; return 1
      try
        Certificate.saveProofs proofs d
        let olean ← IO.FS.readBinFile ((d : System.FilePath) / "LeantoCert.olean")
        let files := (targets.zip results).flatMap fun ((t, out), _) => ((byOut.find? (·.1 == out)).map (·.2)).getD [] |>.map fun (p, text) => (t.code, p, text)
        IO.FS.writeFile ((d : System.FilePath) / "certificate.json") (Certificate.describe mod.toString Leanto.Host.version thms files olean)
        IO.println s!"leanto gen: wrote the proofs, and what they are of, to {d}"
      catch e => IO.eprintln s!"error: {mod}: cannot write the certificate to {d}: {userError e.toString}"; return 1
    match o.emitSchema, schema with
    | some f, some s =>
      -- and once more, by the file system itself, now that every generated file exists:
      -- a schema path that is one of them is not written
      if ← (f : System.FilePath).pathExists then
        let real ← IO.FS.realPath f
        for (out, files) in byOut do
          for p in files.map (·.1) do
            if real == (← try IO.FS.realPath (out / p) catch _ => pure "") then
              IO.eprintln s!"error: {mod}: --emit-schema {f} is {out / p}, which gen wrote: give the schema a path of its own (the schema was not written)"
              return 1
      try
        let p : System.FilePath := f
        if let some parent := p.parent then IO.FS.createDirAll parent
        IO.FS.writeFile p s
      catch e =>
        IO.eprintln s!"error: {mod}: cannot write the schema to {f}: {userError e.toString}"; return 1
    | _, _ => pure ()
    for line in proved do IO.eprintln line
    if o.contract.checkBlocks then
      IO.println s!"leanto gen --check: compared the contract blocks of {mod} with the committed ones; nothing was written and no machines were run"
    else if o.contract.proofs.isEmpty then
      IO.println s!"leanto gen: wrote the generated code for {mod}; no --proofs was given, so no specs/proofs were checked, no contract comments were written, and no machines were run (do not commit this output as final: finish with a proof-checked gen)"
    else
      IO.println s!"leanto gen: wrote the generated code for {mod} with contracts from --proofs {", ".intercalate o.contract.proofs} (those specs/proofs were checked); the committed generated code was not compared (leanto models check / gen --check do that) and no machines were run"
    return 0

/-- The options after the targets; a language's own needs that language among `codes`. -/
partial def opts (codes : List String) : List String → Opts → Option Opts
  | [], o => some o
  | "--ts-imports" :: v :: r, o =>
    if codes.contains "ts" && ["ts", "js", "bare"].contains v then opts codes r { o with tsImports := v } else none
  | "--module" :: m :: r, o => if codes.contains "go" then opts codes r { o with goModule := m } else none
  | "--no-go-mod" :: r, o => if codes.contains "go" then opts codes r { o with noGoMod := true } else none
  | "--rb-namespace" :: n :: r, o => if codes.contains "rb" then opts codes r { o with rbNamespace := n.splitOn "::" } else none
  | "--package" :: p :: r, o => if codes.contains "java" then opts codes r { o with javaPackage := p.splitOn "." } else none
  | "--emit-schema" :: v :: r, o => if o.emitSchema.isNone then opts codes r { o with emitSchema := some v } else none
  | "--proofs" :: r, o => names r fun ms => if o.contract.proofs.isEmpty then some { o with contract.proofs := ms } else none
  | "--explored" :: r, o | "--records" :: r, o => names r fun ms => if o.contract.explored.isEmpty then some { o with contract.explored := ms } else none
  | "--require-spec" :: r, o | "--require-spec=one" :: r, o => opts codes r { o with contract.requireSpec := some .one }
  | "--require-spec=any" :: r, o => opts codes r { o with contract.requireSpec := some .any }
  | "--require-spec=all" :: r, o => opts codes r { o with contract.requireSpec := some .all }
  | "--certificate" :: v :: r, o => if o.certificate.isNone && !o.verify && !v.startsWith "--" then opts codes r { o with certificate := some v } else none
  | "--independent" :: r, o => if o.verify then opts codes r { o with independent := true } else none
  | "--check" :: r, o => opts codes r { o with contract.checkBlocks := true }
  | _, _ => none
where
  names (r : List String) (set : List String → Option Opts) : Option Opts :=
    let (ms, r) := r.span (!·.startsWith "--")
    if ms.isEmpty then none else (set ms).bind (opts codes r)

def usage : String := "usage: leanto gen <Module> --to ts|rb|py|go|rs|java --out <dir> [--to <lang> --out <dir>]... [--emit-schema <file>] [--ts-imports ts|js|bare] (TypeScript) [--module <path>] [--no-go-mod] (Go) [--rb-namespace <A::B>] (Ruby) [--package <a.b>] (Java) [--proofs <Modules...>] [--explored <records...>] [--require-spec[=one|any|all]] [--check] [--certificate <dir>]"

def verifyUsage : String := "usage: leanto verify <Module> <the options that it was generated with, but --certificate> [--independent]: proves the module again, without the cache, and compares the files in --out with what was proved; writes nothing. --independent has the proofs checked by con-ron and nanoda too, which come with Lean"

/-- `--to <lang> --out <dir>`, once or more, and what follows. -/
def targetsOf : List String → List (String × String) × List String
  | "--to" :: code :: "--out" :: out :: rest => let (ts, r) := targetsOf rest; ((code, out) :: ts, r)
  | rest => ([], rest)

unsafe def main : List String → IO UInt32
  | ["gen", "--help"] | ["gen", "-h"] => do IO.println usage; return 0
  | ["verify", "--help"] | ["verify", "-h"] => do IO.println verifyUsage; return 0
  | ["verify"] => do IO.eprintln verifyUsage; return 2
  | cmd :: mod :: rest => do
    let verify := cmd == "verify"
    if verify && (← unchecked) then
      IO.eprintln "error: leanto verify has Lean's kernel check the proofs: unset LEANTO_KERNEL"; return 2
    let (pairs, rest) := targetsOf rest
    if pairs.isEmpty then IO.eprintln usage; return 2
    let codes := pairs.map (·.1)
    unless codes.eraseDups.length == codes.length do IO.eprintln "error: a language is named twice"; return 2
    let some ts := pairs.mapM (fun (code, out) => (targets.find? (·.code == code)).map (·, (out : System.FilePath)))
      | IO.eprintln usage; return 2
    let some o := opts codes rest { verify } | IO.eprintln usage; return 2
    if o.certificate.isSome && (← unchecked) then
      IO.eprintln "error: --certificate is of proofs that Lean's kernel checked: unset LEANTO_KERNEL"; return 2
    if o.certificate.isSome && o.contract.checkBlocks then IO.eprintln "error: --check writes nothing: leave out --certificate"; return 2
    if verify && o.contract.checkBlocks then IO.eprintln "error: --check is for gen: verify compares the whole files"; return 2
    let c := o.contract
    if c.proofs.isEmpty && (c.requireSpec.isSome || c.checkBlocks || !c.explored.isEmpty) then
      IO.eprintln "error: --require-spec, --check and --explored need --proofs <Modules...>"; return 2
    gen ts mod.toName o (codes ++ rest)
  | _ => do IO.eprintln usage; return 2

end Leanto.Cli.Gen
