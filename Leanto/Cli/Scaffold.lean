import Leanto.Cli.Init.Detect

/-! `leanto init`: top-level orchestration and CLI entry point. -/
namespace Leanto.Cli.Scaffold
open LeantoFiles
open System Lean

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
