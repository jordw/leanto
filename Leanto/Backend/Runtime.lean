import Lean
import Leanto.Host

/-!
# The runtime as a file or as an installed package, in every language

By default (`leanto gen … --runtime file`) every backend writes its runtime
next to the generated code: `runtime.ts`, `runtime.rb`, `leanto_rt.py`,
`leanto/rt/*.java`, `rt/*.go`, `src/rt.rs`. Nothing needs installing, and the
runtime is always the version of the code.

`--runtime package` writes no runtime and imports the one installed from
leanto's repository instead (docs/guide.md, "Install the runtime"), so two
generated trees, or two projects, share one runtime: one set of classes, one
`DecodeError`, one map type. Each runtime is built from `runtime/<lang>/` and
is installable straight from the public GitHub repository at the tag
`v<version>` (Go: `runtime/go/v<version>`), with no registry account:

| `--to` | installed as | imported as |
|---|---|---|
| ts | `@leanto/runtime` (release tarball) | `import * as rt from "@leanto/runtime"` |
| go | module `github.com/jordw/leanto/runtime/go` | `github.com/jordw/leanto/runtime/go/rt` |
| rs | crate `leanto-runtime` (Cargo git dependency) | `pub use leanto_runtime as rt;` |
| py | `leanto-runtime` (pip, git URL) | `import leanto_rt as rt` |
| rb | gem `leanto-runtime` (Bundler, git) | `require "leanto/runtime"` |
| java | `com.github.jordw:leanto` (JitPack) | `leanto.rt.*` from the jar |

A runtime's helpers are leanto's internals (any version may add or change
one), so generated code needs the runtime of exactly its own leanto version.
Each language checks it where it can: at compile time (a name that only that
version's runtime defines: `rt.Version_0_7_1` in Go, `rt::VERSION_0_7_1` in
Rust, `Rt.VERSION_0_7_1` in Java; a parameter typed with the version literal
in TypeScript and Python, for tsc and pyright) and, where code is loaded
without one, when it is loaded (`rt.requireVersion`,
`rt.require_version`, `Leanto::Rt.require_version!`).

The version each runtime and its manifest name is checked against
`Host.version` when leanto is compiled (`selfCheck`).

TypeScript's pass is `TSPackage`; Go's import path is decided in the
printer (gofmt sorts imports); the others are passes over the printed files,
here.
-/

namespace Leanto.Backend.Runtime

open Lean

/-- Where generated code gets its runtime. -/
inductive RuntimeMode where
  /-- The runtime written next to the code (the default: nothing to install). -/
  | file
  /-- The runtime installed as a package, at exactly `Host.version`. -/
  | package
  deriving BEq, Inhabited

def RuntimeMode.ofString? : String → Option RuntimeMode
  | "file" => some .file
  | "package" => some .package
  | _ => none

/-- `0.7.1` → `0_7_1`: the suffix of each runtime's version-named constant. -/
def versionIdent : String := Host.version.map fun c => if c.isAlphanum then c else '_'

/-- The tag the runtimes are installed from (Go's module has its own:
`goTag`). -/
def tag : String := s!"v{Host.version}"

/-- The repository, as Cargo, pip and Bundler fetch it. -/
def repoUrl : String := s!"https://{Host.repository}"

/-! ## The runtimes agree with leanto on the version -/

def goSource : String := include_str "../../runtime/go/rt/rt.go"
def goMod : String := include_str "../../runtime/go/go.mod"
def rsSource : String := include_str "../../runtime/rs/rt.rs"
def rsCargo : String := include_str "../../runtime/rs/Cargo.toml"
def pySource : String := include_str "../../runtime/py/leanto_rt/__init__.py"
def pyProject : String := include_str "../../runtime/py/pyproject.toml"
def rbSource : String := include_str "../../runtime/rb/lib/leanto/runtime.rb"
def rbGemspec : String := include_str "../../runtime/rb/leanto-runtime.gemspec"
def javaSource : String := include_str "../../runtime/java/leanto/rt/Rt.java"
def javaPom : String := include_str "../../runtime/java/pom.xml"

/-- Lines (trimmed) each runtime file must contain. -/
def required : List (String × String × List String) :=
  let v := Host.version
  let u := versionIdent
  [("runtime/go/rt/rt.go", goSource, [s!"const Version = \"{v}\"", s!"const Version_{u} = Version"]),
   ("runtime/go/go.mod", goMod, [s!"module {Host.goRuntimeModule}"]),
   ("runtime/rs/rt.rs", rsSource,
     [s!"pub const VERSION: &str = \"{v}\";", s!"pub const VERSION_{u}: &str = VERSION;"]),
   ("runtime/rs/Cargo.toml", rsCargo, [s!"name = \"{Host.rsRuntimeCrate}\"", s!"version = \"{v}\""]),
   ("runtime/py/leanto_rt/__init__.py", pySource,
     [s!"VERSION: Final = \"{v}\"", s!"def require_version(generated_by: Literal[\"{v}\"]) -> None:"]),
   ("runtime/py/pyproject.toml", pyProject, [s!"version = \"{v}\"", "packages = [\"leanto_rt\"]"]),
   ("runtime/rb/lib/leanto/runtime.rb", rbSource, [s!"VERSION = \"{v}\""]),
   ("runtime/rb/leanto-runtime.gemspec", rbGemspec, [s!"s.version = \"{v}\""]),
   ("runtime/java/leanto/rt/Rt.java", javaSource,
     [s!"public static final String VERSION = \"{v}\";", s!"public static final String VERSION_{u} = VERSION;"]),
   ("runtime/java/pom.xml", javaPom, [s!"<version>{v}</version>"])]

/-- Problems with the runtimes' versions. Empty when all is well. -/
def selfCheck : List String :=
  required.flatMap fun (path, src, lines) =>
    let present := (src.splitOn "\n").map (·.trimAscii.copy)
    lines.filterMap fun l =>
      if present.contains l then none
      else some s!"{path} must contain the line `{l}` (leanto's version is {Host.version}, Leanto/Host.lean)"

-- leanto does not build when a runtime and leanto disagree on the version
-- (bump them together: CONTRIBUTING.md, "Releasing").
open Elab Command in
run_cmd do
  unless selfCheck.isEmpty do throwError (String.intercalate "\n" selfCheck)

/-! ## Package mode, per language -/

/-- Replace the first line equal to `old` (with any indentation kept by the
caller) by `new`; insert `extra` before the first empty line after it. -/
def rewriteImport (src : String) (isOld : String → Bool) (new : String) (extra : List String) : String := Id.run do
  let lines := src.splitOn "\n"
  let some i := lines.findIdx? isOld | return src
  let after := (lines.drop (i + 1)).findIdx? (·.isEmpty) |>.map (· + i + 1) |>.getD lines.length
  let out := (lines.take i) ++ [new] ++ (lines.drop (i + 1) |>.take (after - i - 1)) ++ extra ++ lines.drop after
  return "\n".intercalate out

/-- Python: `from <dots> import leanto_rt as rt` becomes `import leanto_rt as
rt`, followed (after the imports) by the version check. -/
def python (files : Array (String × String)) : Array (String × String) :=
  (files.filter (·.1 != "leanto_rt.py")).map fun (p, src) =>
    if !p.endsWith ".py" then (p, src) else
    (p, rewriteImport src (fun l => l.startsWith "from ." && l.endsWith " import leanto_rt as rt")
      "import leanto_rt as rt" ["", s!"rt.require_version(\"{Host.version}\")"])

/-- Ruby: `require_relative "<…>runtime"` becomes `require "leanto/runtime"`,
followed (after the requires) by the version check. -/
def ruby (files : Array (String × String)) : Array (String × String) :=
  -- the gem has the runtime and its RBS (sig/leanto/runtime.rbs)
  (files.filter fun (p, _) => p != "runtime.rb" && p != "sig/runtime.rbs").map fun (p, src) =>
    if !p.endsWith ".rb" then (p, src) else
    (p, rewriteImport src
      (fun l => l.startsWith "require_relative \"" && (l.endsWith "/runtime\"" || l == "require_relative \"runtime\""))
      "require \"leanto/runtime\"" ["", s!"Leanto::Rt.require_version!(\"{Host.version}\")"])

/-- The Java runtime files the jar has (the rest of `leanto/rt/`, `Fn<k>`
interfaces of more arguments than the runtime's, stay generated). -/
def javaRuntimeFiles : List String :=
  ["Rt", "Pair", "PMap", "TreeMap", "Result", "Unit", "Fn3", "Fn4", "Fn5", "Fn6",
   "Codec", "Codecs", "DecodeError", "JsonValue", "WorkflowRecorder"].map (s!"leanto/rt/{·}.java")

/-- Java: no runtime sources; each class using the runtime refers to the
version-named constant, so another version of the jar fails `javac`. -/
def java (files : Array (String × String)) : Array (String × String) :=
  (files.filter (!javaRuntimeFiles.contains ·.1)).map fun (p, src) =>
    if p.startsWith "leanto/rt/" || !(src.splitOn "\nimport leanto.rt.").length > 1 then (p, src) else
    let lines := src.splitOn "\n"
    match lines.findIdx? fun l => l.startsWith "  private " && l.endsWith "() {}" with
    | none => (p, src)
    | some i =>
      let marker := [
        "",
        "  /** The leanto runtime this code was generated for: another version of the jar fails to compile here. */",
        s!"  private static final String LEANTO_RUNTIME = Rt.VERSION_{versionIdent};"]
      let needsImport := !lines.contains "import leanto.rt.Rt;"
      let lines := (lines.take (i + 1)) ++ marker ++ lines.drop (i + 1)
      let lines := if needsImport then
          -- keep the imports sorted: after the last `leanto.rt` import before `Rt`
          let j := (lines.zipIdx.filter fun (l, _) => l.startsWith "import leanto.rt." && l < "import leanto.rt.Rt;").getLast?.map (·.2 + 1)
            |>.getD ((lines.findIdx? (·.startsWith "import leanto.rt.")).getD 0)
          (lines.take j) ++ ["import leanto.rt.Rt;"] ++ lines.drop j
        else lines
      (p, "\n".intercalate lines)

/-- Rust: `pub mod rt;` becomes the crate `leanto-runtime` (a git dependency on
the repository at the tag), with the version-named constant checked. -/
def rust (files : Array (String × String)) : Array (String × String) :=
  (files.filter (·.1 != "src/rt.rs")).map fun (p, src) =>
    if p == "src/lib.rs" then
      (p, src.replace "\npub mod rt;\n" (
        "\npub use leanto_runtime as rt;\n\n" ++
        "/// The leanto runtime this crate was generated for: another version fails to compile here.\n" ++
        s!"const _: &str = rt::VERSION_{versionIdent};\n"))
    else if p == "Cargo.toml" then
      -- a crate whose code uses `Nat`/`Int` has num-* as plain dependencies
      -- and no feature (audit/rs R17): the runtime's `bigint` is then always on
      let lines := src.splitOn "\n"
      let always := lines.any fun l => l.startsWith "num-" && !l.endsWith "optional = true }"
      let feats := if always then ", features = [\"bigint\"]" else ""
      (p, lines.map (fun l =>
          if l.startsWith "num-" then none
          else if l == "[dependencies]" then some (l ++ "\n" ++
            s!"{Host.rsRuntimeCrate} = \{ git = \"{repoUrl}\", tag = \"{tag}\", default-features = false{feats} }")
          else if l.startsWith "bigint = [" then some s!"bigint = [\"{Host.rsRuntimeCrate}/bigint\"]"
          else some l) |>.filterMap id |> "\n".intercalate)
    else (p, src)

end Leanto.Backend.Runtime
