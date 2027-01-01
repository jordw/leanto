import Leanto.Cli.Env
import Leanto.Cli.Manifest
import Leanto.Machine.Compiled
import Leanto.Machine.Gate
import Leanto.Cli.Report

/-! `leanto check` and `leanto summary`: spec verification, machine runs, and certificate checks. -/
open Lean

namespace Leanto.Cli

unsafe def specReport (args : List String) : IO (Option (Environment × Leanto.Specs.Report)) := do
  if args.isEmpty then IO.eprintln usage; return none
  -- the same project setup as `gen` (`--root`, toolchain check, search path)
  let root? ← rootRef.get
  let mods ← args.toArray.flatMapM (expandModule (root?.getD "."))
  let (sysroot, sp) ← Leanto.Host.setup root?
  initSearchPath sysroot sp
  -- a prior import in this process cleared it: `importModules
  -- (loadExts := true)` needs it set again
  refreshBuild sysroot mods
  enableInitializersExecution
  let env ← importModules (mods.map ({ module := · })) {} (trustLevel := trustLevel) (loadExts := true)
  let r ← runCore env (Leanto.Specs.check mods.contains mods.contains)
  return some (env, r)

/-- Whether built module `m` imports, directly or through other modules not
already in `env`, one of `mods`: the environment's own module index prunes
the walk (a module `env` already imported cannot import `mods`, which come
later). A module of the same name from an older layout does not: it imports
the old modules. -/
unsafe def importsAny (env : Environment) (mods : Array Name) (m : Name) : IO Bool := do
  let known := env.header.moduleNames
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[m]
  while let some x := stack.back? do
    stack := stack.pop
    if seen.contains x then continue
    seen := seen.insert x
    if x != m && mods.contains x then return true
    if x != m && known.contains x then continue
    -- the region stays mapped: the names read from it are used below
    let (data, _) ← readModuleData (← findOLean x)
    stack := stack ++ data.imports.map (·.module)
  return false

/-- Where the declaration `proof`, named by a machine's `provedSymmetry` and
not in `env` (the import of `mods`), lives: a built module that imports one
of `mods`, never one chosen by the name alone. The candidates are the
built modules named by prefixes of `proof` (the symmetry proof usually sits
in a module that imports the machine's, named after it); a candidate that
does not import any of `mods` (a stale build output of an earlier module
layout, say) is never imported, and if no candidate qualifies the result
says why, so the machine is refused with that reason. `.ok none`: no
module of that name is built at all. -/
unsafe def findProofModule (env : Environment) (mods : Array Name) (proof : Name) :
    IO (Except String (Option Name)) := do
  let mut cur := proof
  let mut stale : Array String := #[]
  while !cur.isAnonymous do
    let sp ← searchPathRef.get
    if let some path ← sp.findModuleWithExt "olean" cur then
      if mods.contains cur then pure ()
      else if ← importsAny env mods cur then return .ok (some cur)
      else stale := stale.push s!"{cur} ({path}) does not import {", ".intercalate (mods.toList.map toString)}"
    cur := cur.getPrefix
  if stale.isEmpty then return .ok none
  return .error s!"the built module {"; ".intercalate stale.toList}: a stale build output of a moved or renamed module? Rebuild it"

/-- Import, alongside `env0` (the import of `mods`), the built modules that
declare the `proofs` it lacks (`findProofModule`). Returns the environment
and, per proof that cannot be had, the reason: a stale candidate, or an
import that failed (a module whose declarations clash with `mods`'s).
Nothing is skipped silently: `gateMachine` refuses the machine with the
reason. -/
unsafe def importProofModules (env0 : Environment) (mods : Array Name) (proofs : Array Name) :
    IO (Environment × Array (Name × String)) := do
  let mut extra : Array Name := #[]
  let mut want : Array (Name × Name) := #[]
  let mut notes : Array (Name × String) := #[]
  for p in proofs do
    if (env0.find? p).isSome then continue
    match ← findProofModule env0 mods p with
    | .ok (some m) => want := want.push (p, m); unless extra.contains m do extra := extra.push m
    | .ok none => pure ()
    | .error why => notes := notes.push (p, why)
  if extra.isEmpty then return (env0, notes)
  refreshBuild (← Leanto.Host.sysroot ((← rootRef.get).getD ".")) extra
  enableInitializersExecution
  try
    let env ← importModules ((mods ++ extra).map ({ module := · })) {} (trustLevel := trustLevel) (loadExts := true)
    return (env, notes)
  catch e =>
    return (env0, notes ++ want.map fun (p, m) => (p, s!"importing the built module {m} failed: {e}"))

/-- Whether `proof` validates as machine `decl`'s proved symmetry:
the declaration exists (a safe definition or a theorem, never an
axiom), depends only on the standard axioms, and its type is exactly
`decl.IsSymmetryOn Good c` for some `Good` and the machine's own
`canon` `c` — the machine argument definitionally the tagged machine
declaration, and `some c` definitionally the machine's `canon`
projection. Anything else (a missing or ill-typed or non-standard
name) does not validate, and the machine is refused rather than
trusted. -/
unsafe def validSymmetryProof (env : Environment) (decl proof : Name) : IO Bool := do
  let some ci := env.find? proof | return false
  match ci with
  | .thmInfo _ => pure ()
  | .defnInfo v => if v.safety != .safe then return false
  | _ => return false
  let (head, args) := ci.type.consumeMData.getAppFnArgs
  unless head == ``Leanto.Machine.IsSymmetryOn && args.size == 5 do
    return false
  let mArg := args[2]!
  let cArg := args[4]!
  let axs ← runCore env (collectAxioms proof)
  if axs.any (fun ax => !Leanto.Specs.standardAxioms.contains ax) then return false
  try
    let ok ← runCore env (do
      let x ← (Elab.Term.TermElabM.run' do
        let declE := Expr.const decl []
        let hm ← Meta.isDefEq mArg declE
        let canonOpt ← Meta.mkAppM ``Leanto.Machine.canon #[declE]
        let someC ← Meta.mkAppM ``Option.some #[cArg]
        let hc ← Meta.isDefEq someC canonOpt
        return hm && hc).run'
      return x)
    return ok
  catch _ => return false

/-- The one validation both `leanto check` and `leanto machines check` run
before a machine's search: the trust gate (`Leanto.MachineGate.refusal`) and,
for a machine naming a `provedSymmetry`, `validSymmetryProof`. `.ok b`: run it
(`b` is whether a proof validated, the only way the runtime audit is skipped);
`.error text`: refused, with the line to print. -/
unsafe def gateMachine (env : Environment) (decl : Name) (e : Leanto.MachineEntry)
    (notes : Array (Name × String) := #[]) : IO (Except String Bool) := do
  if let some why ← runCore env (Leanto.MachineGate.refusal env decl) then
    return .error s!"{decl}: REFUSED: {why}\n"
  match e.symmetryProof with
  | none => return .ok false
  | some p =>
    if ← validSymmetryProof env decl p.toName then return .ok true
    return .error (s!"{decl}: REFUSED: `provedSymmetry` {p} does not validate: it must name a declaration of type " ++
      "exactly `IsSymmetryOn Good canon` for this machine and its `canon`, with standard axioms only " ++
      "(the symmetry proof's module must be built; it is imported if found) — the runtime audit is not skipped on trust\n" ++
      match notes.find? (·.1 == p.toName) with
      | some (_, why) => s!"{decl}: {why}\n"
      | none => "")

/-- Run every `@[leanto_machine]` declared in `mods`, in the already
imported `env`: `(machineModules, code)` — the named modules declaring a
machine, and 1 if any machine failed, else 3 if any was inconclusive at
the bound (`INCONCLUSIVE (bound)`; 2 is already this command's
usage-error code), else 0. Each machine's entry runs the compiled
search and re-checks both certificates before reporting
(Leanto.Machine). A found machine never skips the spec check: `checkCmd`
runs both. -/
unsafe def runMachines (mods : Array Name) (env : Environment)
    (notes : Array (Name × String) := #[]) : IO (Array Name × UInt32) := do
  -- by the module that declares the machine (as the spec check selects its
  -- specs), never by declaration-name prefix: a machine under any namespace runs
  let decls := (Leanto.allMachineDecls env).filter fun d => mods.contains (Leanto.Specs.moduleOf env d)
  let mut failed := false
  let mut inconclusive := false
  for d in decls do
    match env.evalConst Leanto.MachineEntry {} (Leanto.Machine.entryName d) (checkMeta := false) with
    | .ok e =>
      match ← gateMachine env d e notes with
      | .error text =>
        IO.print text
        failed := true
      | .ok proofChecked =>
        let o := e.run proofChecked
        match Leanto.mutantInfo? env d with
        | some info =>
          let (pass, line) := Leanto.mutantVerdict d info o
          IO.print (if pass then Leanto.expectedText d.toString o.text else o.text)
          IO.print line
          if !pass then failed := true
        | none =>
          IO.print o.text
          if !o.ok && !o.inconclusive then failed := true
          if o.inconclusive then inconclusive := true
    | .error err => IO.eprintln s!"leanto check: {d}: {err}"; failed := true
  return (mods.filter fun m => decls.any (Leanto.Specs.moduleOf env · == m),
    if failed then 1 else if inconclusive then 3 else 0)

/-- An axiom `native_decide` generated, recognised by provenance and shape
(there is no marker in the environment: on this toolchain (Lean 4.36) the
axiom is an ordinary `axiomInfo` named `<decl>._native.native_decide.ax_N_M`
whose type is `@Eq Bool (@Decidable.decide p inst) true`, with no aux
definition left behind). Accepted only when ALL hold:
- `ax` is an axiom declared in one of `machineMods` (the named modules that
  declare a machine), and `<decl>` is a constant declared in that same module;
- its name ends `._native.native_decide.ax_…`;
- its type has exactly the shape above, with `p` and `inst` closed (no free
  variables, metavariables or level parameters);
- `decide p` evaluates to `true` here, by the compiler, which is the claim
  `native_decide` made (so a hand-written axiom of this shape that is false
  is rejected; one that is true adds nothing).
`Lean.ofReduceBool`/`Lean.trustCompiler` are not exempt: they do not occur on
this toolchain. A hand-written `False` axiom of the same name fails the shape. -/
unsafe def isNativeDecideAxiom (env : Environment) (machineMods : Array Name) (ax : Name) : CoreM Bool := do
  let some (.axiomInfo ci) := env.find? ax | return false
  let .str (.str (.str decl "_native") "native_decide") last := ax | return false
  if !last.startsWith "ax_" || decl.isAnonymous then return false
  let m := Leanto.Specs.moduleOf env ax
  if !machineMods.contains m || !env.contains decl || Leanto.Specs.moduleOf env decl != m then
    return false
  let .app (.app (.app (.const ``Eq [_]) (.const ``Bool [])) lhs) (.const ``Bool.true []) :=
    ci.type.consumeMData | return false
  let .app (.app (.const ``Decidable.decide []) p) inst := lhs | return false
  let closed (e : Expr) := !e.hasLooseBVars && !e.hasFVar && !e.hasMVar && !e.hasLevelParam
  if !ci.levelParams.isEmpty || !closed p || !closed inst then return false
  try
    withoutModifyingEnv do
      let aux := `_leanto_native_decide_check
      let decl : DefinitionVal := { name := aux, levelParams := [], type := Expr.const ``Bool [],
                                    value := lhs, hints := .abbrev, safety := .safe, all := [aux] }
      addAndCompile (.defnDecl decl)
      evalConst Bool aux
  catch _ => return false

/-- The `Leanto.Machine` constants whose `Bool` verdict a machine
certificate theorem states: the safety certificate (`certified`, and
the `checkCertificate`/`checkCertificateFast` it wraps), the settle
ranking (`checkSettleCertificate`/`checkSettleCertificateFast`), the
symmetry-quotient certificate (`certifiedBy`, which checks the quotient
machine's certificate), and the liveness certificates (`liveCertified`,
and the `checkLiveCert*` checks it wraps). -/
def certHeads : List Name :=
  [``Leanto.Machine.certified, ``Leanto.Machine.certifiedBy, ``Leanto.Machine.liveCertified,
   ``Leanto.Machine.checkCertificate, ``Leanto.Machine.checkCertificateFast,
   ``Leanto.Machine.checkSettleCertificate, ``Leanto.Machine.checkSettleCertificateFast,
   ``Leanto.Machine.checkLiveCert, ``Leanto.Machine.checkLiveCertFast,
   ``Leanto.Machine.checkLiveCertWith]

/-- Whether `e` is, literally, an application of one of `certHeads`
(`Machine.certified m`, `liveCertified m …`, `checkCertificate …`), or the
`!` (`not`) of one. An expression that merely mentions a certificate check
(`m.certified && decide (…)`, `decide (…) || …`) is not one. -/
partial def isCertCheck (e : Expr) : Bool :=
  match e.consumeMData with
  | .app (.const ``not []) x => isCertCheck x
  | e => match e.getAppFn with
    | .const n _ => certHeads.contains n
    | _ => false

/-- Whether `p` is a machine-certificate statement: `<check> = true` or
`<check> = false` (the negative certificate: the check is rejected,
centrepiece of the liveness fixtures), where `<check>` is `isCertCheck`: a
certificate head applied to its arguments, optionally under `!`. -/
def certEq (p : Expr) : Bool :=
  match p.consumeMData with
  | .app (.app (.app (.const ``Eq [_]) (.const ``Bool [])) lhs) (.const ``Bool.true []) =>
    isCertCheck lhs
  | .app (.app (.app (.const ``Eq [_]) (.const ``Bool [])) lhs) (.const ``Bool.false []) =>
    isCertCheck lhs
  | _ => false

/-- For a `native_decide` axiom (see `isNativeDecideAxiom`): the
declaration it was generated for, and whether the proposition it
decides is a machine-certificate statement (`certEq`). -/
def nativeAxInfo (env : Environment) (ax : Name) : Option (Name × Bool) := do
  let .str (.str (.str decl "_native") "native_decide") last := ax | none
  if !last.startsWith "ax_" || decl.isAnonymous then none else
  let some (.axiomInfo ci) := env.find? ax | none
  let .app (.app (.app (.const ``Eq [_]) (.const ``Bool [])) lhs) (.const ``Bool.true []) :=
    ci.type.consumeMData | none
  let .app (.app (.const ``Decidable.decide []) p) _inst := lhs | none
  return (decl, certEq p)

/-- The theorems of the machine modules that `leanto check` exempts from
the bad-theorems report, by fixpoint over a precisely delimited class.
A theorem `t` in a machine module is exempt when every non-standard
axiom it uses is a validated `native_decide` axiom (`isNativeDecideAxiom`)
and, for each such axiom, the declaration it was generated for is either
`t` itself discharging a machine-certificate statement (`certEq` of the
decided proposition: `<m>.certified = true`, `liveCertified`,
`certifiedBy …`, a `checkCertificate`/`checkSettleCertificate`/
`checkLiveCert*` equation, including `= false`), or an already-exempt
theorem. The base is therefore exactly the certificate theorems (and
`native_decide`s inline in a lifting proof, whose decided proposition
is a certificate equation); the closure adds the lifting theorems built
only from them (a theorem applying `invariant_of_certified`,
`live_of_certified`, `settled_of_certificates`, … to a certificate
theorem). Anything else — an unrelated `native_decide` in a machine
module, `sorryAx`, a forged axiom — still fails. Spec proofs are never
exempted by this: they are judged by their own status in the report. -/
unsafe def exemptTheorems (env : Environment) (machineMods : Array Name) : CoreM NameSet := do
  let mut candidates : Array Name := #[]
  for (n, ci) in env.constants.toList do
    match ci with
    | .thmInfo _ =>
      if !n.isInternalDetail && machineMods.contains (Leanto.Specs.moduleOf env n) then
        candidates := candidates.push n
    | _ => pure ()
  let mut axsOf : Std.HashMap Name (Array Name) := {}
  let mut validated : Std.HashMap Name Bool := {}
  for t in candidates do
    let allAxs ← collectAxioms t
    let axs := allAxs.filter (fun ax => !(Leanto.Specs.standardAxioms.contains ax))
    axsOf := axsOf.insert t axs
    for ax in axs do
      unless validated.contains ax do
        validated := validated.insert ax (← isNativeDecideAxiom env machineMods ax)
  let mut exempt : NameSet := {}
  let mut changed := true
  while changed do
    changed := false
    for t in candidates do
      if exempt.contains t then continue
      let mut ok := true
      for ax in (axsOf.getD t #[]) do
        match nativeAxInfo env ax, validated.getD ax false with
        | some (d, isCert), true =>
          if !(exempt.contains d || (d == t && isCert)) then
            ok := false
            break
        | _, _ =>
          ok := false
          break
      if ok then
        exempt := exempt.insert t
        changed := true
  return exempt

/-- The Spec↔Proof check over `mods`, in the already imported `env`.
Machine interactions, both narrow: a bad theorem in a machine module is
exempt only when it is a machine-certificate theorem or a lifting
theorem built only from them (`exemptTheorems`) — `sorryAx`, any other
axiom, and any unrelated `native_decide` still fail; and when machines
ran (`machineMods` non-empty) and the named modules hold no specs at
all, there is no spec report to print, but any bad theorems that remain
are printed and fail the check. A spec proof using non-standard axioms
still fails on the spec's own status (reported as `proved by
native_decide (compiler-trusted)` when that is all it uses). A named
module holding neither a machine nor a spec (nor a proof of one) is
named in a note on stderr; the exit code is unchanged.
Everything else is judged exactly as the spec check always did. -/
unsafe def checkSpecsIn (mods : Array Name) (env : Environment) (machineMods : Array Name) : IO UInt32 := do
  let r ← runCore env (Leanto.Specs.check mods.contains mods.contains)
  let exempt ← if machineMods.isEmpty then pure {} else runCore env (exemptTheorems env machineMods)
  let mut bad := #[]
  for (n, axs) in r.badTheorems do
    unless exempt.contains n do bad := bad.push (n, axs)
  let r := { r with badTheorems := bad }
  for s in r.specs do
    unless s.status.ok do
      Report.problem "spec" [("spec", .str s.name.toString), ("module", .str s.module.toString), ("status", .str s.status.label),
        ("proof", match s.proof with | some p => .str p.toString | none => .null)]
  for (n, axs) in bad do Report.problem "theorem" [("theorem", .str n.toString), ("axioms", toJson (axs.map toString))]
  -- a named module that checked nothing (no machine, no spec, no proof of
  -- one) is named on stderr, never a silent success; the exit code is as
  -- it was (0 when nothing failed)
  let touched := machineMods ++ r.specs.map (·.module) ++
    r.specs.filterMap (fun s => s.proof.map (Leanto.Specs.moduleOf env))
  for m in mods do
    unless touched.contains m do
      IO.eprintln s!"leanto check: note: {m}: no @[leanto_machine] and no specs in this module (nothing checked)"
  if !machineMods.isEmpty && r.specs.isEmpty then
    for (n, axs) in bad do
      IO.print s!"{n}: depends on {if axs.contains `sorryAx then "sorryAx" else s!"non-standard axioms: {axs.toList}"}\n"
    return if bad.isEmpty then 0 else 1
  IO.print r.render
  return if r.ok then 0 else 1

/-- `leanto check <Module|Dir>...`: run the `@[leanto_machine]` machines
in the named modules, then the Spec↔Proof check over the same arguments
— both, always (a machine under e.g. `Specs/` must never silently stop
the spec check), importing the modules once at the spec check's trust
level. Exit 1 if either part fails, else 3 if a machine was
inconclusive at the bound; 2 is reserved for usage errors. -/
unsafe def checkCmd (args : List String) : IO UInt32 := do
  if args.isEmpty then IO.eprintln usage; return 2
  let root? ← rootRef.get
  let mods ← args.toArray.flatMapM (expandModule (root?.getD "."))
  let (sysroot, sp) ← Leanto.Host.setup root?
  initSearchPath sysroot sp
  enableInitializersExecution
  -- the machines' compiled code (if built), loaded before the import runs its initializers
  refreshBuild sysroot mods
  Leanto.Compiled.prepare sysroot mods
  let env0 ← importModules (mods.map ({ module := · })) {} (trustLevel := trustLevel) (loadExts := true)
  -- A machine's proved symmetry may live in a module that imports the
  -- machine's (so it is not among the named modules): if such a name
  -- is not in the environment yet, import the built module it lives
  -- in as well, so `runMachines` can validate it. Only the named
  -- modules' machines run and are spec-checked, as before.
  let mut proofs : Array Name := #[]
  for d in (Leanto.allMachineDecls env0).filter (fun d => mods.contains (Leanto.Specs.moduleOf env0 d)) do
    if let .ok e := env0.evalConst Leanto.MachineEntry {} (Leanto.Machine.entryName d) (checkMeta := false) then
      if let some p := e.symmetryProof then proofs := proofs.push p.toName
  let (env, notes) ← importProofModules env0 mods proofs
  let nMachines := ((Leanto.allMachineDecls env).filter fun d =>
    mods.contains (Leanto.Specs.moduleOf env d)).size
  let (machineMods, machineCode) ← runMachines mods env notes
  let specCode ← checkSpecsIn mods env machineMods
  -- the final line says what was and was not run: machines are run only
  -- in the named modules, never discovered ones (`leanto machines check`)
  let modList := ", ".intercalate (mods.toList.map toString)
  -- on stderr: stdout is exactly the machine/spec report (the machine
  -- tests diff it against Lean's own run of the same checks)
  if nMachines == 0 then
    IO.eprintln s!"leanto check: checked the specs/proofs of {modList}; no machines in those modules were run (machines in other modules, e.g. <Model>/Machine.lean under the convention, are not run here: `leanto machines check` discovers them)"
  else
    IO.eprintln s!"leanto check: checked the specs/proofs of {modList} and ran {nMachines} machine(s) in those modules; machines in other modules are not run here (`leanto machines check` discovers them)"
  -- a failure (1) outranks inconclusive (3); usage errors exit 2 before this
  return if machineCode == 1 || specCode == 1 then 1 else max machineCode specCode

unsafe def summary (args : List String) : IO UInt32 := do
  let some (env, r) ← specReport args | return 2
  IO.print (← runCore env (Leanto.Summary.render r).run')
  return 0


end Leanto.Cli
