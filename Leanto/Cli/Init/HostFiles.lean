import Leanto.Cli.Init.Config

/-! `leanto init`: `lakefile.toml`, host build/script files, and linter exclusions. -/
namespace Leanto.Cli.Scaffold
open LeantoFiles
open System Lean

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


end Leanto.Cli.Scaffold
