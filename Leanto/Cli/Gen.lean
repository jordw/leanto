import Leanto.Cli.Main
import Leanto.Cli.Certificate
import Leanto.Cli.Gen.TypeScript
import Leanto.Cli.Gen.Go
import Leanto.Cli.Gen.Ruby
import Leanto.Cli.Gen.Python
import Leanto.Cli.Gen.Java
import Leanto.Cli.Gen.Rust
import Leanto.Cli.Gen.CrossModel
import Leanto.Cli.Gen.Cache
import Leanto.Cli.Gen.Files
import Leanto.Frontend.HostTwin
import Leanto.Frontend.Deep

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

/-- What is kept of a gen's proofs, for a certificate or other checkers: the theorems about each language's file, and all of the proofs. -/
structure Kept where
  theorems : List (String × List Name) := []
  env : Option Environment := none

/-- What to do about the names of types and constructors, in a file that can't be read back: those with more than letters,
digits and `_` in them, which not every language takes. (Lean allows them in `«»`.) -/
def oddNames (env : Environment) (st : Frontend.St) : Option String :=
  let odd := st.types.toList.flatMap fun t => match t.lean.getAppFn.constName? with
    | some c => match env.find? c with
      | some (.inductInfo iv) => (c :: iv.ctors).filterMap fun n => match n with
        | .str _ s => if s.all fun c => c.isAlphanum || c == '_' then none else some s!"«{s}»"
        | _ => none
      | _ => []
    | none => []
  if odd.isEmpty then none else some s!"A type's or a constructor's name is written into the generated code, and not each language takes these: {", ".intercalate odd.eraseDups}. Rename them, with letters, digits and _ only"

/-- Translate `roots` together, write the text, and prove each of them, for each target. The
translation, and its proof, depend only on whether the language has `forms`: targets that agree
share them, and targets with one `cfgKey` share the kernel's check that the program translates. `stage` holds the target it is at,
and whether it is past what comes before any language. `core` alone, without `prove`: only that the translation can be proved, not that
the languages' texts can. -/
def build (ts : List Target) (o : Opts) (mod : Name) (roots : List Name) (notes : String → List (Name × List String) := fun _ => [])
    (twinOf : List (Name × Name) := []) (twinTypes : List (Name × Name) := [])
    (noTwin : List (Name × String) := [])
    (names : Option (IO.Ref (List (String × List (Name × String) × List (String × List String) × List String × List Name × TypeParams.Ways))) := none) (prove := true) (core := prove) (stage : Option (IO.Ref (Option (Target × Bool))) := none) (kept : Option (IO.Ref Kept) := none) :
    MetaM (List (Nat × List (String × String) × List (String × String × List String))) := do
  let pubRoots := roots
  let roots := roots ++ twinOf.map (·.2)
  let mut cores : List (Bool × St × Name) := []
  let mut out := []
  for t in ts do
    if let some r := stage then r.set (some (t, false))
    let (st, base) ← match cores.find? (·.1 == t.forms) with
      | some (_, st, base) => pure (st, base)
      | none => do
        let t0 ← IO.monoMsNow
        progress s!"translating {roots.length} functions (and what they call)..."
        let st ← translateAll roots t.forms
        -- cross-model: omit what a dependency model owns (its file carries
        -- it, exported as its core layer; this file imports that file)
        let env ← getEnv
        let depModels := o.deps.map (·.model)
        -- (a type of a model further down is in that model's file: one more of it here would be another type)
        let lower := (below o).map (·.model)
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
            | some mm => if depModels.contains mm || lower.contains mm then some c else none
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
        -- (without `prove` nothing is written, and nothing said to be checked: that the proof can be made is enough)
        if prove then proveAll base st false
        else if core then withOptions (debug.skipKernelTC.set · true) (proveAll base st false)
        smallLog s!"proved to the core in {(← IO.monoMsNow) - t1} ms"
        progress s!"proved to the core in {secs ((← IO.monoMsNow) - t1)}" 
        pure (st, base)
    if let some r := stage then r.set (some (t, true))
    cores := (t.forms, st, base) :: cores
    checkNameCollisions t st pubRoots twinTypes
    let deep ← Leanto.Frontend.Deep.notes st pubRoots t.code (← t.nests st pubRoots)
    let contract := notes t.code
    let said := deep.map (fun (r, ls) => (r, ls ++ (match contract.lookup r with | some c => "" :: c | none => []))) ++
      contract.filter fun (r, _) => (deep.lookup r).isNone
    let st := { st with notes := said, coreTypes := ((closure o.cross).flatMap fun b => ((b.names.lookup t.code).map (·.2.2.2.1)).getD []).eraseDups.filter st.omitTypes.contains }
    -- (Go and Rust hold an option of an option as they do any other)
    let theirs := ((closure o.cross).flatMap fun b => ((b.names.lookup t.code).map (·.2.2.2.2)).getD []).eraseDups
    let ways ← if ["go", "rs"].contains t.code then pure [] else TypeParams.waysOf (st.types.toList.map (·.lean)) twinTypes theirs st.omitTypes
    TypeParams.use ways (st.types.toList.map (·.lean))
    let t2 ← IO.monoMsNow
    if let f :: _ := TypeScript.untwinned st (TypeScript.converted st pubRoots) then
      if let some (_, why) := noTwin.find? fun (r, _) => st.plain.find? r == some f then
        throwError "{f}: its lists can't be converted for the host with a proof: {why}"
      throwError "{f}: its lists can't be converted for the host with a proof. A type that it takes or returns has an index, or a value as a parameter, beside a list: write the type out for the one that you use, or keep the list outside of it"
    let i := (ts.findIdx? (·.code == t.code)).getD 0
    let m := mod.components.map (·.toString)
    let env ← getEnv
    let (files, pub) ← try t.files o m st pubRoots catch e =>
      let some hint := oddNames env st | throw e
      throwError "{(← e.toMessageData.toString).replace ", which is a bug in leanto" ""}\n{hint}"
    -- the models further down whose types this file names: it imports their files too (and no others: Go refuses an import that isn't used)
    let text := ((files.head?).map (·.2)).getD ""
    let named := (below o).filter fun b =>
      applyReplaces t.code text (replacesFor t { o with deps := [⟨b.model, b.module, [], typesOf env st b.model⟩], cross := [b] } st i text) (t.ownPath o m) != text
    let o := { o with deps := (o.deps.map fun d => { d with types := (d.types ++ typesOf env st d.model).eraseDups }) ++
                        named.map fun b => ⟨b.model, b.module, [], typesOf env st b.model⟩
                      cross := o.cross ++ named }
    let st := { st with deps := o.deps.map (fun d => (d.model, d.module)) }
    let (files, pub) ← if named.isEmpty then pure (files, pub) else t.files o m st pubRoots
    let files := if o.deps.isEmpty then files else transformFiles t o st mod i files
    -- the public names by the Lean function they are the code of (`st.plain`)
    let pub := pub.filterMap fun (n, p, ps) => (st.plain.toList.find? (·.2 == n)).map fun (l, _) => (l.toString, p, ps)
    let t3 ← IO.monoMsNow
    smallLog s!"printed {t.name} in {t3 - t2} ms"
    if let some r := names then
      let (ns, used) ← t.names o m st pubRoots (pub.map (·.2.1))
      let ns := ns.filter fun (f, _) => !st.omitFns.contains f
      r.modify ((t.code, ns.filterMap fun (f, n) => (st.plain.toList.find? (·.2 == f)).map fun (l, _) => (l, n),
        ns.filterMap (fun (f, n) => (st.fns.toList.find? (·.name == f)).map fun g => (n, (callsOf g.code).map fun c => (ns.lookup c).getD c)), used, TypeScript.coreTypes st pubRoots, ways) :: ·)
    if !prove then
      out := out ++ [(st.fns.size, files, pub)]
      continue
    progress s!"proving to {t.name}..."
    -- (before the theorems about the tree: they use that the whole program translates, which this check works out as well)
    let t4 ← IO.monoMsNow
    let some (_, text) := files.head? | throwError "no file"
    let public_ := pub.filterMap fun (l, n, _) => (st.plain.toList.find? (·.1.toString == l)).map fun (_, f) => (f, n)
    let (thms, not) ← t.prove { text, m, o, cfg := t.cfg st, base, key := t.cfgKey, st, roots, pubRoots, pub := public_, deps := t.deps o i m o.cross }
    smallLog s!"proved {thms.length} of {roots.length} functions to the file's text in {(← IO.monoMsNow) - t4} ms; not covered: {", ".intercalate not}"
    let not := not ++ (pubRoots.filter fun r => !(pub.any (·.1 == r.toString))).map (s!"{·}, which isn't exported")
    -- a function that isn't as the proofs say is no code to hand out
    unless not.isEmpty && (t.leavesOutTwins || thms.length == roots.length) do
      let why := (oddNames env st).getD "This is a limit or a bug of leanto's, not a mistake in your Lean: a smaller function, or another name for one that is also a variable's or a field's, can get past it. Please report it, with the function"
      throwError "the file isn't what was proved: {", ".intercalate not}. Nothing was written. {why}"
    if let some k := kept then k.modify fun k => { k with theorems := k.theorems ++ [(t.code, thms)] }
    let thms ← TypeScript.proveLang t.lang t.ok t.suffix (t.cfg st) base st roots (key := t.cfgKey)
    smallLog s!"proved to {t.name} in {(← IO.monoMsNow) - t3} ms"
    progress s!"proved to {t.name} in {secs ((← IO.monoMsNow) - t3)}" 
    unless thms.length == roots.length do throwError "{roots.length} functions but {thms.length} theorems"
    out := out ++ [(st.fns.size, files, pub)]
  if let some k := kept then let env ← getEnv; k.modify ({ · with env := some env })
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
transformed), for the comparison `gen` makes and the core names it exports. It isn't proved: its own gen did that, and what a
model uses of it is proved again as part of that model. -/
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
      dep.module dRoots (fun _ => []) twinOf twinTypes (names := some names) (prove := false)) with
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
  else "proved, from the Lean definition to this code and the runtime functions that it calls"

/-- The contract of each of `roots`, from the specs and their proofs, or the exit code. -/
unsafe def contracts (env : Environment) (mod : Name) (roots : List Name) (o : Leanto.Cli.ContractOptions) (loaded : ImportState) :
    IO (Except UInt32 ((String → List (Name × List String)) × List Leanto.Schema.Guarantee)) := do
  if o.proofs.isEmpty then return .ok (fun _ => [], [])
  let mut fns : Array (Name × String) := #[]
  for r in roots do
    let source := match ← run1 env (findDeclarationRanges? r) with
      | .ok (some d) => s!"{path (mod.components.map (·.toString))}.lean:{d.range.pos.line}"
      | _ => ""
    fns := fns.push (r, source)
  match ← Leanto.Cli.contractsFor mod fns o loaded with
  | .error c => return .error c
  | .ok (cs, docs, through) =>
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
    -- the model's folder (`Placement`, or `tests/fixtures/small/Fixtures/Models/B`): the
    -- fix line names its Spec.lean and Proof.lean
    let hint := "/".intercalate ((Leanto.targetModel mod).components.map toString)
    if let some e := Leanto.Cli.requireSpecError all o hint through then
      if let some gate := o.requireSpec then
        for c in Leanto.Contract.lacking all gate do
          Leanto.Cli.Report.problem "missing-spec" [("function", .str c.fn), ("source", .str c.source), ("status", .str c.statusLabel),
            ("specs", toJson (c.specs.toList.map fun s => Json.mkObj [("spec", .str s.name), ("file", .str s.file), ("line", toJson s.line),
              ("status", .str s.statusText), ("onlyAssumes", toJson (s.position == .assumes))])),
            ("notCounted", toJson ((through.filter (·.1.toString == c.fn)).map fun (_, s, v) => Json.mkObj [("spec", .str s.toString), ("through", .str v.toString)]))]
      IO.eprintln e; return .error 1
    return .ok (fun _ => all.toList.map fun c => (c.fn.toName, Leanto.Contract.contractLinesOf c (translation := says)), guarantees)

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

/-- What gen works on: the module, loaded, and what of it is generated. -/
structure Job where
  targets : List (Target × System.FilePath)
  mod : Name
  /-- With the dependencies in it (`deps`, `cross`). -/
  o : Opts
  env : Environment
  roots : List Name

/-- Only the path after `--emit-schema` is left out of the cache's key: whether there is a schema is in it, so an entry without one is
never served to a gen that emits it, and where the schema goes is no matter to the proof. -/
def schemaless : List String → List String
  | "--emit-schema" :: _ :: r => "--emit-schema" :: schemaless r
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
  let (env, loaded) ← Leanto.Cli.importMore default (#[mod] ++ (targets.map (·.1.imports)).toArray)
  -- only this model's own tagged declarations: gen of A does not export B's operations just because A imports B
  let roots ← rootsOf env mod
  if roots.isEmpty then refuse mod "no function has `@[leanto]`"
  orRefuse mod (checkPublicSigs env roots)
  let deps ← orRefuse mod (run1 env (computeDeps mod roots))
  let cross ← deps.mapM fun dep => orRefuse mod (at_ := s!"{dep.module}: ") (buildDep targets o env dep)
  checkDepCode targets mod (closure cross)
  return (sysroot, { targets, mod, o := { o with deps, cross }, env, roots }, loaded)

/-- Says which of the functions can't be proved, or `e` if each can by itself. It failed at `t`: in that language if `inT`, else before any. -/
def blame (j : Job) (t : Target) (inT : Bool) (e : String) (build : List Name → IO (Except String Unit)) (prove := true) : IO Unit := do
  let mut bad := 0
  for r in j.roots do
    if let .error e ← build [r] then
      bad := bad + 1
      let at_ := match ← run1 j.env (place r) with | .ok p => p | .error _ => ""
      -- (what the translation says may begin with the function that it is about)
      let e := userError e
      IO.eprintln s!"{at_}error: {if e.startsWith s!"{r}: " then e else s!"{r}: {e}"}"
  let ok := s!"{j.roots.length - bad} of {j.roots.length} functions"
  let all := ", ".intercalate (j.targets.map (·.1.name))
  if bad == 0 then IO.eprintln s!"error: {j.mod}: {userError e}"
  else if !prove then IO.eprintln s!"leanto: {j.mod}: {ok} can be translated"
  else if inT || j.targets.length == 1 then IO.eprintln s!"leanto: {j.mod}: {ok} proved from Lean to {t.name}; nothing written"
  else IO.eprintln s!"leanto: {j.mod}: {ok} can be translated, to any language; nothing written ({all})"

/-- The files for each target, proved: now, or before on these exact inputs, whose files are `cached`. -/
def prove (j : Job) (cache : Option System.FilePath) (cached : Option Cached)
    (notes : String → List (Name × List String)) (guarantees : List Leanto.Schema.Guarantee) (kept : IO.Ref Kept) : Step Cached := do
  let whyNot ← IO.mkRef []
  let (env, twinOf, twinTypes) ← orRefuse j.mod (Leanto.Frontend.HostTwin.make j.env j.mod j.roots run1 runCommands (some whyNot))
  let noTwin ← whyNot.get
  let ts := j.targets.map (·.1)
  if let some c := cached then
    if let .ok results ← run1 env (build ts j.o j.mod j.roots notes twinOf twinTypes (noTwin := noTwin) (prove := false)) then
      let now : Cached := ⟨results, j.roots.length, guarantees⟩
      if (Lean.ToJson.toJson now).compress == (Lean.ToJson.toJson c).compress then
        IO.eprintln "leanto: proved before on these exact inputs (the gen cache, .lake/leanto-gen-cache)"
        return now
      IO.eprintln "leanto: the gen cache holds something else than what was proved; proving again"
  let stage ← IO.mkRef none
  match ← run1 env (build ts j.o j.mod j.roots notes twinOf twinTypes (noTwin := noTwin) (stage := some stage) (kept := some kept)) with
  | .ok results =>
    let c : Cached := ⟨results, j.roots.length, guarantees⟩
    if let some f := cache then writeCached f c
    return c
  | .error e =>
    if let some (t, inT) ← stage.get then blame j t inT e fun rs => do
      -- (the files of the models that it uses are by the languages' places: of `t` alone, the first)
      let o := { j.o with cross := j.o.cross.map (·.only ((ts.findIdx? (·.code == t.code)).getD 0)) }
      return (← run1 env (build [t] o j.mod rs notes (twinOf.filter (rs.contains ·.1)) twinTypes (noTwin := noTwin))).map fun _ => ()
    throw 1

/-- `--emit-schema`: its path and its text, from the public names that the printers recorded and the module's own signatures. -/
def schemaOf (j : Job) (c : Cached) : Step (Option (String × String)) := do
  let some f := j.o.emitSchema | return none
  let pubs := (j.targets.map (·.1.code)).zip (c.results.map (·.2.2))
  -- the schema has no type for a callback
  let callbacks ← callbackRoots j.env j.roots
  unless callbacks.isEmpty do
    IO.println s!"note: {", ".intercalate (callbacks.map (·.toString))}: takes a function as a parameter, so it is left out of the schema"
  return some (f, ← orRefuse j.mod (run1 j.env (Leanto.Schema.schemaText j.mod (j.roots.filter (!callbacks.contains ·)) pubs c.guarantees)))

/-- The theorems about every language's file, and the proofs that they are in. -/
def Kept.all (k : Kept) (j : Job) : Step (List Name × Environment) := do
  let some env := k.env | refuse j.mod "the proofs weren't kept"
  if k.theorems.map (·.1) != j.targets.map (·.1.code) || k.theorems.any (·.2.isEmpty) then refuse j.mod "a language has no theorem"
  return ((k.theorems.flatMap (·.2)).eraseDups, env)

/-- `leanto verify --independent`. -/
def checkIndependently (sysroot : System.FilePath) (j : Job) (k : Kept) : Step Unit := do
  progress "checking the proofs with con-ron and nanoda..."
  let (want, env) ← k.all j
  let no ← ExceptT.lift <| IO.FS.withTempDir fun d => do
    try Certificate.saveProofs env d; Certificate.independent sysroot (← searchPathRef.get) d want
    catch e => return some e.toString
  if let some no := no then refuse j.mod no
  IO.println s!"leanto verify: {j.mod}: con-ron and nanoda, which have none of the code of Lean's kernel, accept the {want.length} theorems about the files and all that they rest on"

/-- `--certificate <dir>`. -/
def writeCertificate (j : Job) (k : Kept) (dirs : Array (System.FilePath × Files)) (dir : System.FilePath) : Step Unit := do
  let (_, env) ← k.all j
  orRefuse j.mod (at_ := s!"cannot write the certificate to {dir}: ") do
    try
      Certificate.saveProofs env dir
      let files := j.targets.flatMap fun (t, out) => ((dirs.toList.lookup out).getD []).map fun (p, text) => (t.code, p, text)
      IO.FS.writeFile (dir / "certificate.json")
        (Certificate.describe j.mod.toString Leanto.Host.version k.theorems files (← IO.FS.readBinFile (dir / "LeantoCert.olean")))
      return .ok ()
    catch e => return .error e.toString
  IO.println s!"leanto gen: wrote the proofs, and what they are of, to {dir}"

/-- What gen says at its end, by its options. -/
def wrote (mod : Name) (o : Opts) : String :=
  if o.contract.checkBlocks then
    s!"leanto gen --check: compared the contract blocks of {mod} with the committed ones; nothing was written and no machines were run"
  else if o.contract.proofs.isEmpty then
    s!"leanto gen: wrote the generated code for {mod}; no --proofs was given, so no specs/proofs were checked, no contract comments were written, and no machines were run (do not commit this output as final: finish with a proof-checked gen)"
  else
    s!"leanto gen: wrote the generated code for {mod} with contracts from --proofs {", ".intercalate o.contract.proofs} (those specs/proofs were checked); the committed generated code was not compared (leanto models check / gen --check do that) and no machines were run"

/-- Generate `mod` for each target into its directory; what they share is done once. Nothing is written unless every target is proved. -/
unsafe def gen (targets : List (Target × System.FilePath)) (mod : Name) (o : Opts) (args : List String := []) : Step Unit := do
  let exe ← ownHash
  let (sysroot, j, loaded) ← load targets mod o
  let dir ← cacheDir
  let cache := (← cacheKey sysroot j.env loaded exe mod (schemaless args) o).map fun k => dir / (k ++ ".json")
  let cached ← match cache with | some f => readCached f | none => pure none
  let (notes, guarantees) ← ExceptT.mk (contracts j.env mod j.roots o.contract loaded)
  let kept ← IO.mkRef {}
  let c ← prove j cache cached notes guarantees kept
  let files := c.results.map (·.2.1)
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
    proved := (targets.zip c.results).map fun ((t, _), (n, _)) =>
      s!"leanto: {mod}: {c.roots} of {c.roots} functions proved from Lean to {t.name} ({n} with what they call){kernel}"
  if let some (f, _) := schema then checkSchemaPath mod f dirs
  if o.verify then
    compareFiles mod dirs schema
    if o.independent then checkIndependently sysroot j (← kept.get)
    for line in proved do IO.eprintln line
    IO.println s!"leanto verify: {mod}: proved again without the cache, by Lean's kernel, and the {(dirs.toList.map (·.2.length)).sum} files on disk are what was proved, to the byte; nothing was written"
    return
  progress "writing generated code..."
  writeFiles mod dirs
  if let some d := o.certificate then writeCertificate j (← kept.get) dirs d
  if let some (f, text) := schema then writeSchema mod dirs f text
  for line in proved do IO.eprintln line
  -- (from the text, so that it is the same when the proof is the cache's)
  let deep := (files.head?.toList.flatMap fun fs => fs.flatMap fun (_, text) => Leanto.Frontend.Deep.said text).eraseDups
  unless deep.isEmpty do
    IO.eprintln s!"note: not every function is a loop, and a deep recursion overflows the stack (docs/guide.md, \"What is trusted\"): limit what a user can pass"
    for s in deep do IO.eprintln s!"note: {s}"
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
    if let some n := o.crateName then
      unless codes.contains "rs" do IO.eprintln "error: --crate-name is for Rust: add --to rs --out <dir>"; return 2
      unless crateNameOk n do
        IO.eprintln s!"error: --crate-name {n}: a crate's name is of ASCII letters, digits, `-` and `_`, starts with a letter, and is no Rust keyword and no crate that the code needs ({", ".intercalate takenCrates})"; return 2
    if o.certificate.isSome && (← unchecked) then
      IO.eprintln "error: --certificate is of proofs that Lean's kernel checked: unset LEANTO_KERNEL"; return 2
    if o.certificate.isSome && o.contract.checkBlocks then IO.eprintln "error: --check writes nothing: leave out --certificate"; return 2
    if verify && o.contract.checkBlocks then IO.eprintln "error: --check is for gen: verify compares the whole files"; return 2
    let c := o.contract
    if c.proofs.isEmpty && (c.requireSpec.isSome || c.checkBlocks) then
      IO.eprintln "error: --require-spec and --check need --proofs <Modules...>"; return 2
    match ← (gen ts mod.toName o (codes ++ rest)).run with
    | .ok () => return 0
    | .error code => return code
  | _ => do IO.eprintln usage; return 2

end Leanto.Cli.Gen
