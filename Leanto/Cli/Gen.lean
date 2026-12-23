import Leanto.Cli.Main
import Leanto.Cli.SameCode
import Leanto.Cli.Certificate
import Leanto.Cli.Gen.TypeScript
import Leanto.Cli.Gen.Go
import Leanto.Cli.Gen.Ruby
import Leanto.Cli.Gen.Python
import Leanto.Cli.Gen.Java
import Leanto.Cli.Gen.Rust
import Leanto.Cli.Gen.CrossModel
import Leanto.Cli.Gen.Cache
import Leanto.Frontend.HostTwin

/-!
# `leanto gen <Module> --to <language> --out <dir>`, proved

Every `@[leanto]` function of the module, and of the modules it imports, is translated and proved from
Lean to the language; only then is anything written. A function that can't be proved is an error, with
its place and why. There is one file for the module, and the runtime.

What differs between languages is in Leanto/Cli/Gen/<Language>.lean, a `Target` each; here they are all the same.
-/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Backend

def targets : List Target := [ts, go, rb, py, java, rust]

/-- `Module.lean:line` of a declaration. -/
def place (n : Name) : CoreM String := do
  let env ← getEnv
  let some m := (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i]? | return ""
  let file := path (m.components.map (·.toString)) ++ ".lean"
  let some r ← findDeclarationRanges? n | return s!"{file}: "
  return s!"{file}:{r.range.pos.line}:{r.range.pos.column + 1}: "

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
    let sp := t.publicName plain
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
    let sp := t.typeName c
    match seenTypes.find? (·.1 == sp) with
    | some (_, other) =>
      throwError "{← place other}{other} and {← place c}{c}: types are both called {sp} in {t.name}; rename one of them, so one name cannot mean two types"
    | none => seenTypes := seenTypes ++ [(sp, c)]

/-- Translate `roots` together, write the text, and prove each of them, for each target. The
translation, and its proof, depend only on whether the language has `forms`: targets that agree
share them, and targets with one `cfgKey` share the kernel's check that the program translates. -/
def build (ts : List Target) (o : Opts) (mod : Name) (roots : List Name) (notes : List (Name × List String) := [])
    (twinOf : List (Name × Name) := []) (twinTypes : List (Name × Name) := [])
    (names : Option (IO.Ref (List (String × List (Name × String) × List (String × List String) × List String))) := none) (prove := true)
    (kept : Option (IO.Ref (List (String × List Name) × Option Environment)) := none) :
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
    let t4 ← IO.monoMsNow
    let some (_, text) := files.head? | throwError "no file"
    let i := (ts.findIdx? (·.code == t.code)).getD 0
    let m := mod.components.map (·.toString)
    if let some r := names then
      let (ns, used) ← t.names o m st pubRoots (pub.map (·.2.1))
      let ns := ns.filter fun (f, _) => !st.omitFns.contains f
      r.modify ((t.code, ns.filterMap fun (f, n) => (st.plain.toList.find? (·.2 == f)).map fun (l, _) => (l, n),
        ns.filterMap (fun (f, n) => (st.fns.toList.find? (·.name == f)).map fun g => (n, (callsOf g.code).map fun c => (ns.lookup c).getD c)), used) :: ·)
    let public_ := pub.filterMap fun (l, n, _) => (st.plain.toList.find? (·.1.toString == l)).map fun (_, f) => (f, n)
    let (thms, not) ← t.prove { text, m, o, cfg := t.cfg st, base, key := t.cfgKey, st, roots, pubRoots, pub := public_, deps := t.deps o i m o.cross }
    smallLog s!"proved {thms.length} of {roots.length} functions to the file's text in {(← IO.monoMsNow) - t4} ms; not covered: {", ".intercalate not}"
    let not := not ++ (pubRoots.filter fun r => !(pub.any (·.1 == r.toString))).map (s!"{·}, which isn't exported")
    -- a function that isn't as the proofs say is no code to hand out
    unless not.isEmpty && (t.leavesOutTwins || thms.length == roots.length) do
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
      let files ← match ← t.shared mod out files with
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

/-- The options after the targets: `gen`'s, and those of the languages `ts`. -/
partial def opts (ts : List Target) : List String → Opts → Option Opts
  | [], o => some o
  | "--emit-schema" :: v :: r, o => if o.emitSchema.isNone then opts ts r { o with emitSchema := some v } else none
  | "--proofs" :: r, o => names r fun ms => if o.contract.proofs.isEmpty then some { o with contract.proofs := ms } else none
  | "--require-spec" :: r, o | "--require-spec=one" :: r, o => opts ts r { o with contract.requireSpec := some .one }
  | "--require-spec=any" :: r, o => opts ts r { o with contract.requireSpec := some .any }
  | "--require-spec=all" :: r, o => opts ts r { o with contract.requireSpec := some .all }
  | "--certificate" :: v :: r, o => if o.certificate.isNone && !o.verify && !v.startsWith "--" then opts ts r { o with certificate := some v } else none
  | "--independent" :: r, o => if o.verify then opts ts r { o with independent := true } else none
  | "--check" :: r, o => opts ts r { o with contract.checkBlocks := true }
  | args, o => (ts.findSome? (·.option args o)).bind fun (o, r) => opts ts r o
where
  names (r : List String) (set : List String → Option Opts) : Option Opts :=
    let (ms, r) := r.span (!·.startsWith "--")
    if ms.isEmpty then none else (set ms).bind (opts ts r)

def usage : String := "usage: leanto gen <Module> --to ts|rb|py|go|rs|java --out <dir> [--to <lang> --out <dir>]... [--emit-schema <file>] " ++
  String.join ((targets.filter (·.usage != "")).map fun t => s!"{t.usage} ({t.name}) ") ++ "[--proofs <Modules...>] [--require-spec[=one|any|all]] [--check] [--certificate <dir>]"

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
    let target (p : String × String) : Option (Target × System.FilePath) := (targets.find? (·.code == p.1)).map fun t => (t, p.2)
    let some ts := pairs.mapM target
      | IO.eprintln usage; return 2
    let some o := opts (ts.map (·.1)) rest { verify } | IO.eprintln usage; return 2
    if o.certificate.isSome && (← unchecked) then
      IO.eprintln "error: --certificate is of proofs that Lean's kernel checked: unset LEANTO_KERNEL"; return 2
    if o.certificate.isSome && o.contract.checkBlocks then IO.eprintln "error: --check writes nothing: leave out --certificate"; return 2
    if verify && o.contract.checkBlocks then IO.eprintln "error: --check is for gen: verify compares the whole files"; return 2
    let c := o.contract
    if c.proofs.isEmpty && (c.requireSpec.isSome || c.checkBlocks) then
      IO.eprintln "error: --require-spec and --check need --proofs <Modules...>"; return 2
    gen ts mod.toName o (codes ++ rest)
  | _ => do IO.eprintln usage; return 2

end Leanto.Cli.Gen
