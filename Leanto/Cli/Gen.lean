import Leanto.Cli.Main
import Leanto.Cli.Gen.TypeScript
import Leanto.Cli.Gen.Go
import Leanto.Cli.Gen.Ruby
import Leanto.Cli.Gen.Python
import Leanto.Cli.Gen.Java
import Leanto.Cli.Gen.Rust
import Leanto.Cli.Gen.Cache
import Leanto.Cli.Gen.Compile
import Leanto.Cli.Gen.Contracts
import Leanto.Cli.Gen.Job
import Leanto.Cli.Gen.Proofs

/-!
# `leanto gen <Module> --to <language> --out <dir>`, proved

Every `@[leanto]` function of the module, and of the modules it imports, is translated and proved from
Lean to the language; only then is anything written. A function that can't be proved is an error, with
its place and why. There is one file for the module, and the runtime.

What differs between languages is in Leanto/Cli/Gen/<Language>.lean, a `Target` each; here they are all the same. The stages are in
Leanto/Cli/Gen/: a module's functions and the models it uses (Job.lean), its program (Program.lean), and in each language its files
and their proof (Page.lean), one after the other in Build.lean.
-/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Backend

def targets : List Target := [ts, go, rb, py, java, rust]

/-- `--compile`, and the path after `--emit-schema`, are left out of the cache's key: whether there is a schema is in it, so an entry without one is
never served to a gen that emits it, and where the schema goes is no matter to the proof. -/
def schemaless : List String → List String
  | "--emit-schema" :: _ :: r => "--emit-schema" :: schemaless r
  | "--compile" :: r => schemaless r
  | a :: r => a :: schemaless r
  | [] => []

/-- Loads the module, and generates the models that it uses, whose files must be there already. -/
unsafe def load (targets : List (Target × System.FilePath)) (mod : Name) (o : Opts) : Step (System.FilePath × Job × ImportState) := do
  let (sysroot, sp) ← Leanto.Host.setup (← Leanto.Cli.rootRef.get)
  initSearchPath sysroot sp
  -- the module, and the specs and proofs of `--proofs`, are brought up to date with their sources (a name among them that is none is
  -- refused by `proofsEnv`)
  let root := (← Leanto.Cli.rootRef.get).getD "."
  let proofs ← ((do try o.contract.proofs.toArray.flatMapM (Leanto.Cli.expandModule root) catch _ => pure #[]) : IO (Array Name))
  Leanto.Cli.refreshBuild sysroot (#[mod] ++ proofs)
  for (t, _) in targets do
    Leanto.Host.needs t.imports s!"leanto gen --to {t.code}"
  unless ← readOr (do (← findOLean mod).pathExists) false do
    refuse mod "there is no such module here: gen takes a module's name (`Rates.Api`, for Rates/Api.lean), in the Lake project that has it, and the module has to build"
  let (env, loaded) ← Leanto.Cli.importMore default (#[mod] ++ (targets.map (·.1.imports)).toArray)
  let j ← jobOf env targets mod o
  checkDepCode targets mod (closure j.o.cross)
  return (sysroot, j, loaded)

/-- The files for each target, proved: now, or before on these exact inputs, whose files are `cached`. With the build, which has
what a certificate needs of the proofs if they were made now. -/
def prove (j : Job) (cache : Option System.FilePath) (cached : Option Cached)
    (contract : String → List (Name × List String)) (guarantees : List Leanto.Schema.Guarantee) : Step (Cached × Built) := do
  let (env, x) ← j.exports
  let entry (b : Built) : Cached := ⟨b.outputs, j.roots.length, guarantees⟩
  if let some c := cached then
    if let .ok b ← run1 env (build (j.targets.map (·.1)) j.o x .print contract) then
      if (Lean.ToJson.toJson (entry b)).compress == (Lean.ToJson.toJson c).compress then
        IO.eprintln "leanto: proved before on these exact inputs (the gen cache, .lake/leanto-gen-cache)"
        return (entry b, b)
      IO.eprintln "leanto: the gen cache holds something else than what was proved; proving again"
  let b ← j.build env x .all contract
  if let some f := cache then writeCached f (entry b)
  return (entry b, b)

/-- `--emit-schema`: its path and its text, from the public names that the printers recorded and the module's own signatures. -/
def schemaOf (j : Job) (c : Cached) : Step (Option (String × String)) := do
  let some f := j.o.emitSchema | return none
  let pubs := (j.targets.map (·.1.code)).zip (c.results.map (·.pub))
  let params := (j.targets.map (·.1.code)).zip (c.results.map (·.params))
  -- the schema has no type for a callback
  let callbacks ← callbackRoots j.env j.roots
  unless callbacks.isEmpty do
    IO.println s!"note: {", ".intercalate (callbacks.map (·.toString))}: takes a function as a parameter, so it is left out of the schema"
  return some (f, ← orRefuse j.mod (run1 j.env (Leanto.Schema.schemaText j.mod (j.roots.filter (!callbacks.contains ·)) pubs c.guarantees params)))

/-- What gen says at its end, by its options. -/
def wrote (mod : Name) (o : Opts) : String :=
  let uncompiled := if o.compile then "" else "no compiler has read it (--compile has the language's own do that), "
  if o.contract.checkBlocks then
    s!"leanto gen --check: compared the contract blocks of {mod} with the committed ones; nothing was written and no machines were run"
  else if o.contract.proofs.isEmpty then
    s!"leanto gen: wrote the generated code for {mod}; no --proofs was given, so no specs/proofs were checked, no contract comments were written, {uncompiled}and no machines were run (do not commit this output as final: finish with a proof-checked gen)"
  else
    s!"leanto gen: wrote the generated code for {mod} with contracts from --proofs {", ".intercalate o.contract.proofs} (those specs/proofs were checked); the committed generated code was not compared (leanto models check / leanto verify do that), {uncompiled}and no machines were run"

/-- Generate `mod` for each target into its directory; what they share is done once. Nothing is written unless every target is proved. -/
unsafe def gen (targets : List (Target × System.FilePath)) (mod : Name) (o : Opts) (args : List String := []) : Step Unit := do
  let exe ← ownHash
  let (sysroot, j, loaded) ← load targets mod o
  let dir ← cacheDir
  let cache := (← cacheKey sysroot j.env loaded exe mod (schemaless args) o).map fun k => dir / (k ++ ".json")
  let cached ← match cache with | some f => readCached f | none => pure none
  let (contract, guarantees) ← ExceptT.mk (contracts j.env mod j.roots o.contract loaded)
  let (c, built) ← prove j cache cached contract guarantees
  let files := c.results.map (·.files)
  checkDepFiles targets mod (closure j.o.cross) files
  let schema ← schemaOf j c
  let mut dirs := #[]
  let mut proved := []
  if o.contract.checkBlocks then
    for ((_, out), files) in targets.zip files do
      let code ← Leanto.Cli.checkBlocksIn out files.toArray (owner := mod.toString)
      if code != 0 then throw code
  else
    dirs ← byDirectory targets j.o mod files
    let kernel := if ← unchecked then "; NOT checked by Lean's kernel (LEANTO_KERNEL=skip)" else ""
    proved := (targets.zip c.results).map fun ((t, _), r) =>
      s!"leanto: {mod}: {c.roots} of {c.roots} functions proved from Lean to {t.name} ({r.size} with what they call){kernel}"
  if let some (f, _) := schema then checkSchemaPath mod f dirs
  if o.compile then compileFiles targets j.o mod files
  if o.verify then
    compareFiles mod dirs schema
    if o.independent then checkIndependently sysroot j built.kept
    for line in proved do IO.eprintln line
    IO.println s!"leanto verify: {mod}: proved again without the cache, by Lean's kernel, and the {(dirs.toList.map (·.2.length)).sum} files on disk are what was proved, to the byte; nothing was written"
    return
  progress "writing generated code..."
  dirs ← oneAtATime do
    -- (what is beside them can be another's since)
    let dirs ← if o.contract.checkBlocks then pure dirs else byDirectory targets j.o mod files
    writeFiles mod dirs
    return dirs
  if let some d := o.certificate then writeCertificate j built.kept dirs d args
  if let some (f, text) := schema then writeSchema mod dirs f text
  for line in proved do IO.eprintln line
  for s in built.renamed do IO.eprintln s!"note: {s}"
  unless built.recursion.isEmpty do
    IO.eprintln s!"note: not every function is a loop, and a deep recursion overflows the stack (docs/guide.md, \"What is trusted\"): limit what a user can pass"
    for s in built.recursion do IO.eprintln s!"note: {s}"
  IO.println (wrote mod o)

/-- The options after the targets: `gen`'s, and those of the languages `ts`. -/
partial def opts (ts : List Target) : List String → Opts → Option Opts
  | [], o => some o
  | "--emit-schema" :: v :: r, o => if o.emitSchema.isNone then opts ts r { o with emitSchema := some v } else none
  | "--crate-name" :: v :: r, o => if o.crateName.isNone then opts ts r { o with crateName := some v } else none
  | "--proofs" :: r, o => names r fun ms => if o.contract.proofs.isEmpty then some { o with contract.proofs := ms } else none
  | "--require-spec" :: r, o | "--require-spec=one" :: r, o => opts ts r { o with contract.requireSpec := some .one }
  | "--require-spec=any" :: r, o => opts ts r { o with contract.requireSpec := some .any }
  | "--require-spec=all" :: r, o => opts ts r { o with contract.requireSpec := some .all }
  | "--certificate" :: v :: r, o => if o.certificate.isNone && !o.verify && !v.startsWith "--" then opts ts r { o with certificate := some v } else none
  | "--independent" :: r, o => if o.verify then opts ts r { o with independent := true } else none
  | "--compile" :: r, o => opts ts r { o with compile := true }
  | "--check" :: r, o => opts ts r { o with contract.checkBlocks := true }
  | args, o => (ts.findSome? (·.option args o)).bind fun (o, r) => opts ts r o
where
  names (r : List String) (set : List String → Option Opts) : Option Opts :=
    let (ms, r) := r.span (!·.startsWith "--")
    if ms.isEmpty then none else (set ms).bind (opts ts r)

def usage : String := "usage: leanto gen <Module> --to ts|rb|py|go|rs|java --out <dir> [--to <lang> --out <dir>]... [--emit-schema <file>] " ++
  String.join ((targets.filter (·.usage != "")).map fun t => s!"{t.usage} ({t.name}) ") ++ "[--proofs <Modules...>] [--require-spec[=one|any|all]] [--check] [--compile] [--certificate <dir>]"

def verifyUsage : String := "usage: leanto verify <Module> <the options that it was generated with, but --certificate> [--independent]: proves the module again, without the cache, and compares the files in --out with what was proved; writes nothing. --independent has the proofs checked by con-ron and nanoda too, which come with Lean"

/-- Each `--to <lang> --out <dir>`, and the other options, which can be anywhere. -/
partial def targetsOf : List String → List (String × String) × List String
  | "--to" :: code :: rest =>
    let (between, after) := rest.span fun o => o != "--out" && o != "--to"
    let (out, after) := match after with | "--out" :: out :: after => ([(code, out)], after) | _ => ([], after)
    let (ts, r) := targetsOf after
    (out ++ ts, (if out.isEmpty then ["--to", code] else []) ++ between ++ r)
  | o :: rest => let (ts, r) := targetsOf rest; (ts, o :: r)
  | [] => ([], [])

/-- The first option of `rest` that isn't one for the languages `ts`, with what follows it. -/
def notAnOption (ts : List Target) (rest : List String) : Option String :=
  let parts := rest.foldl (init := ([] : List (List String))) fun ps x => match ps with
    | p :: ps' => if x.startsWith "--" then [x] :: ps else (p ++ [x]) :: ps'
    | [] => [[x]]
  (parts.reverse.find? fun p => (opts ts p {}).isNone).map (" ".intercalate ·)

unsafe def main : List String → IO UInt32
  | ["gen", "--help"] | ["gen", "-h"] => do IO.println usage; return 0
  | ["verify", "--help"] | ["verify", "-h"] => do IO.println verifyUsage; return 0
  | ["verify"] => do IO.eprintln verifyUsage; return 2
  | cmd :: mod :: rest => do
    let verify := cmd == "verify"
    if verify && (← unchecked) then
      IO.eprintln "error: leanto verify has Lean's kernel check the proofs: unset LEANTO_KERNEL"; return 2
    let (pairs, rest) := targetsOf rest
    if pairs.isEmpty then IO.eprintln s!"error: no `--to <language> --out <dir>`\n{usage}"; return 2
    let codes := pairs.map (·.1)
    unless codes.eraseDups.length == codes.length do IO.eprintln "error: a language is named twice"; return 2
    let target (p : String × String) : Option (Target × System.FilePath) := (targets.find? (·.code == p.1)).map fun t => (t, p.2)
    let some ts := pairs.mapM target
      | IO.eprintln s!"error: --to {((pairs.find? (target · |>.isNone)).map (·.1)).getD ""}: the languages are {", ".intercalate (targets.map (·.code))}\n{usage}"; return 2
    let some o := opts (ts.map (·.1)) rest { verify }
      | IO.eprintln s!"error: {match notAnOption (ts.map (·.1)) rest with | some p => s!"`{p}` is no option of {cmd}, or not for {", ".intercalate codes}" | none => "an option is given twice"}\n{usage}"; return 2
    if let some n := o.crateName then
      unless codes.contains "rs" do IO.eprintln "error: --crate-name is for Rust: add --to rs --out <dir>"; return 2
      unless crateNameOk n do
        IO.eprintln s!"error: --crate-name {n}: a crate's name is of ASCII letters, digits, `-` and `_`, starts with a letter, and is no Rust keyword and no crate that the code needs ({", ".intercalate takenCrates})"; return 2
    if o.certificate.isSome && (← unchecked) then
      IO.eprintln "error: --certificate is of proofs that Lean's kernel checked: unset LEANTO_KERNEL"; return 2
    if o.certificate.isSome && o.contract.checkBlocks then IO.eprintln "error: --check writes nothing: leave out --certificate"; return 2
    if o.compile && o.contract.checkBlocks then IO.eprintln "error: --check compares comments: leave out --compile"; return 2
    if verify && o.contract.checkBlocks then IO.eprintln "error: --check is for gen: verify compares the whole files"; return 2
    let c := o.contract
    if c.proofs.isEmpty && (c.requireSpec.isSome || c.checkBlocks) then
      IO.eprintln "error: --require-spec and --check need --proofs <Modules...>"; return 2
    match ← (gen ts mod.toName o (codes ++ rest)).run with
    | .ok () => return 0
    | .error code => return code
  | _ => do IO.eprintln usage; return 2

end Leanto.Cli.Gen
