import Leanto.Cli.Env
import Leanto.Cli.Manifest
import Leanto.Cli.CheckCmd
import Leanto.Cli.EvalCmd
import Leanto.Cli.SchemaCmd

/-!
# The `leanto` command line

Re-exports `Env`, `Manifest`, `CheckCmd`, and `EvalCmd`, adds contract/block
checks for `gen --proofs`, and dispatches top-level commands.
-/
open Lean

namespace Leanto.Cli

/-! ## Contracted exports: `leanto contract`, `gen --proofs` (Leanto/Contract.lean) -/

/-- The modules that `--proofs` names (gen has brought them up to date with their sources), and an environment with them and `mod`; kept for
the next that asks. `s`: what is loaded already. -/
unsafe def proofsEnv (s : ImportState) (mod : Name) (o : ContractOptions) : IO (Array Name × Environment) := do
  let root? ← rootRef.get
  let (sysroot, sp) ← Leanto.Host.setup root?
  initSearchPath sysroot sp
  let proofMods ← o.proofs.toArray.flatMapM (expandModule (root?.getD "."))
  let want := #[mod] ++ proofMods
  if let some (ms, env) ← proofsEnvCache.get then if ms == want then return (proofMods, env)
  -- (what is loaded has leanto's own modules too: proofs with a name of theirs are loaded by themselves)
  let (env, _) ← try importMore s want catch _ => importMore default want
  proofsEnvCache.set (some (want, env))
  return (proofMods, env)

/-- The contracts of the public functions `fnsSrc` of `mod` (each with its
source): the specs of `o.proofs` that mention each, with their proofs checked as
`leanto check` does. `.error` (exit code 1, the problems printed) when a
listed spec has no proof, a `sorry` or a non-standard axiom. -/
unsafe def contractsFor (mod : Name) (fnsSrc : Array (Name × String)) (o : ContractOptions) (loaded : ImportState) :
    IO (Except UInt32 (Array Leanto.Contract.FnContract × Std.HashMap String String × List (Name × Name × Name))) := do
  let (proofMods, env) ← proofsEnv loaded mod o
  let fns : Std.HashSet Name := fnsSrc.foldl (init := {}) fun s (f, _) => s.insert f
  let (r, a, refined, constants) ← runCore env do
    let r ← Leanto.Specs.check proofMods.contains proofMods.contains
    let a ← Leanto.Contract.analyze r fns proofMods.contains
    let refined ← (Leanto.Contract.refinedParams fns.toArray).run'
    let constants ← (Leanto.Contract.constantFns fns.toArray).run'
    pure (r, a, refined, constants)
  -- warnings (Leanto.Vacuous): a proved spec that says nothing; never a failure
  for w in a.warnings do IO.eprintln w
  unless a.problems.isEmpty do
    for p in a.problems do IO.eprintln p
    return .error 1
  -- each spec's doc comment, as `leanto summary` reports it (for `--emit-schema`'s guarantees)
  let specNames := (a.refs.map (·.2.name)).toList.eraseDups
  let docs ← runCore env do
    let mut out : Std.HashMap String String := {}
    for n in specNames do
      let flat (d : String) : String :=
        " ".intercalate ((d.trimAscii.toString.splitOn "\n").map fun l => l.trimAscii.toString)
      let doc := ((← findDocString? (← getEnv) n.toName).map flat).getD ""
      out := out.insert n doc
    pure out
  let cs := Leanto.Contract.build fnsSrc a.refs refined (constants := constants)
  let bare := match o.requireSpec with
    | some gate => ((Leanto.Contract.lacking cs gate).filter (·.status.isNone)).toList.map (·.fn.toName)
    | none => []
  let through ← if bare.isEmpty then pure [] else runCore env (Leanto.Contract.reachedThrough r bare proofMods.contains)
  return .ok (cs, docs, through)

/-- `--require-spec`: the public functions that do not meet the gate, as an
error text, or `none`. `=all` also names each spec of such a function that is
not a proof (tested only, proved under assumptions, or vacuous). `through`: the
specs that don't count for a function, and why (`Leanto.Contract.reachedThrough`). -/
def requireSpecError (cs : Array Leanto.Contract.FnContract) (o : ContractOptions)
    (model : String := "") (through : List (Name × Name × Name) := []) : Option String :=
  o.requireSpec.bind fun gate =>
    let bad := Leanto.Contract.lacking cs gate
    if bad.isEmpty then none else
      let src (c : Leanto.Contract.FnContract) := if c.source.isEmpty then "" else s!" ({c.source})"
      -- how to fix it, under the model convention (`model` is the model's
      -- folder path, e.g. `Placement`): a spec in its Spec.lean, a proof in
      -- its Proof.lean
      let fix (c : Leanto.Contract.FnContract) : String :=
        if model.isEmpty then "" else
          -- (a project without the convention has its own modules)
          let (spec, proof) := if o.proofs.isEmpty || o.proofs.contains (model.replace "/" "." ++ ".Spec") then (s!"{model}/Spec.lean", s!"{model}/Proof.lean")
            else let ms := s!"the modules of --proofs ({", ".intercalate o.proofs})"; (ms, ms)
          if !c.specs.any (·.position == .result) then
            s!"    add a spec in {spec}{if spec == proof then ", and its proof" else s!" and its proof in {proof}"}\n"
          else
            -- a vacuous spec has its proof: it is the spec that has to say more
            let (empty, open_) := (c.specs.toList.filter (!·.isProof)).partition (·.vacuous.isSome)
            let names (l : List Leanto.Contract.SpecRef) : String := ", ".intercalate (l.map (·.name)).eraseDups
            (if open_.isEmpty then "" else s!"    prove {names open_} in {proof}\n") ++
            (if empty.isEmpty then "" else
              s!"    {names empty}: proved, but says nothing: strengthen or replace it in {spec}, and its proof{if spec == proof then "" else s!" in {proof}"}\n")
      -- specs that only assume something of the function don't count: say so
      let assumed (c : Leanto.Contract.FnContract) : String :=
        let specs := (c.specs.filter (·.position == .assumes)).toList.map (·.name)
        if !(c.specs.all (·.position == .assumes)) || specs.isEmpty then "" else
          s!"    {", ".intercalate specs}: only a hypothesis (left of a →) mentions {c.fn}, so it doesn't count: it says nothing if {c.fn} never gives that\n" ++
          s!"    say when {c.fn} gives what, as in: {c.fn} … = <the result meant> ↔ <what the arguments are then>\n" ++
          s!"    or say something of each result: match {c.fn} … with | <the result meant> => <what holds> | <the others> => <when they come>\n"
      let hidden (c : Leanto.Contract.FnContract) : String := String.join <|
        ((through.filter (·.1.toString == c.fn)).map fun (_, s, v) =>
          s!"    {s} doesn't count: it reaches {c.fn} through {v}, which isn't defined beside the specs, so it isn't looked into\n" ++
          s!"    define {v} in {if model.isEmpty then "a spec module" else s!"{model}/Spec.lean"}, or say what {c.fn} gives in the spec itself\n").eraseDups
      match gate with
      | .all =>
        some <| s!"error: --require-spec=all: {bad.size} public function(s) not meeting it (every spec proved):\n" ++
          String.join (bad.toList.map fun c =>
            s!"  {c.fn}{src c}: {c.statusLabel}\n" ++
            String.join ((c.specs.filter (!·.isProof)).toList.map fun s =>
              s!"    {s.name} ({s.file}{if s.line == 0 then "" else s!":{s.line}"}): {s.statusText}\n") ++ assumed c ++ hidden c ++ fix c)
      | _ =>
        let any := gate == .any
        let need := if any then "a spec (proved, or tested only)" else "a proved spec"
        some <| s!"error: --require-spec{if any then "=any" else ""}: {bad.size} public function(s) without {need}:\n" ++
          String.join (bad.toList.map fun c => s!"  {c.fn}{src c}: {c.statusLabel}\n" ++ assumed c ++ hidden c ++ fix c)

/-- `gen --check`: the contract blocks of the generated `files` against the
ones already in `out`. Prints each stale block's first differing line. A
committed file whose blocks would no longer be generated (the file is still
written without them, or is no longer written: `.leanto-files` lists it) is
stale too: its blocks claim what the code no longer says. -/
def checkBlocksIn (out : System.FilePath) (files : Array (String × String)) (owner : Option String := none) : IO UInt32 := do
  let mut stale := 0
  let mut blocks := 0
  let committedText (path : String) : IO String := do
    let some file ← underOut out path (create := false) | return ""
    match ← entryType? file with
      | some .file => IO.FS.readFile file
      | _ => pure ""
  for (path, text) in files do
    let fresh := Leanto.Contract.contractBlocks text
    if fresh.isEmpty then
      let old := Leanto.Contract.contractBlocks (← committedText path)
      unless old.isEmpty do
        stale := stale + 1
        IO.eprintln s!"{out / path}: stale contract block(s): {old.length} committed, none generated now"
      continue
    blocks := blocks + fresh.length
    let some file ← underOut out path (create := false)
      | IO.eprintln s!"{out / path}: missing (generate it)"; stale := stale + 1; continue
    let committed ← match ← entryType? file with
      | some .file => IO.FS.readFile file
      | _ => pure ""
    let old := Leanto.Contract.contractBlocks committed
    if old == fresh then continue
    stale := stale + 1
    IO.eprintln s!"{file}: stale contract block(s): {old.length} committed, {fresh.length} generated now"
    for (o, n) in (old.zip fresh) do
      if o != n then
        let pair := (o.zip n).find? fun (a, b) => a != b
        match pair with
        | some (a, b) => IO.eprintln s!"  committed: {a}\n  generated: {b}"
        | none => IO.eprintln s!"  committed {o.length} lines, generated {n.length}"
        break
  -- files the last run wrote (the manifest) that this one would not
  let manifest := out / manifestName
  if let some .file ← entryType? manifest then
    let paths := files.map (·.1)
    for (p, os) in (← IO.FS.lines manifest).map manifestEntry do
      if p.isEmpty || paths.contains p || (owner.isSome && os.any (some · != owner)) then continue
      let old := Leanto.Contract.contractBlocks (← try committedText p catch _ => pure "")
      unless old.isEmpty do
        stale := stale + 1
        IO.eprintln s!"{out / p}: no longer generated, but has {old.length} contract block(s)"
  if blocks == 0 && stale == 0 then
    IO.eprintln "leanto: --check: nothing to check (no contract block would be generated)"
    return 1
  if stale == 0 then IO.println s!"contract blocks up to date ({blocks})"
  return if stale == 0 then 0 else 1


unsafe def run : List String → IO UInt32
  -- `machines` is dispatched in `main` (like `models`/`model`), not here
  | ["--help"] => do IO.println usage; return 0
  | ["list", mod] => do
    let env ← loadEnv mod.toName
    for n in Leanto.exportedDecls env do
      IO.println n
    return 0
  | "init" :: rest => Leanto.Cli.Scaffold.main rest
  | "check" :: rest => checkCmd rest
  | "summary" :: rest => summary rest
  | "schema" :: "diff" :: rest => Leanto.Cli.SchemaCmd.diffCmd rest
  | _ => do
    IO.eprintln usage
    return 2

/-- Every command but `--version` imports the host's modules with their
environment extensions loaded (`loadExts := true`: the `@[leanto]` attribute,
matcher info, instances), which Lean allows only after
`enableInitializersExecution`, because loading them runs the `initialize`
declarations of the imported modules. So leanto runs the host project's
initializers, as `lean` and `lake build` do: run it only on projects whose
code you would build (SECURITY.md, "Running leanto on a project"). -/
unsafe def main (gen models machines rules : List String → IO UInt32) (args : List String) : IO UInt32 := do
  enableInitializersExecution
  match args with
  | ["--version"] =>
    IO.println s!"leanto {Leanto.Host.version} (Lean {Lean.versionString})"; return 0
  | "--root" :: dir :: rest => rootRef.set (some dir); main gen models machines rules rest
  | "gen" :: _ | "verify" :: _ => gen args
  | "models" :: _ | "model" :: _ => models args
  | "machines" :: _ => machines args
  | "lint" :: _ | "api" :: _ | "eval" :: _ => rules args
  | _ => run args

end Leanto.Cli
