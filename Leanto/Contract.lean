import Lean
import Leanto.Specs
import Leanto.IR
import Leanto.Backend.Common
import Leanto.ContractData
import Leanto.ContractKits

/-!
# Contracted exports: computing a function's contract (proposals/rpc-interface.md)

`leanto contract` and `leanto gen --proofs` pair each public (`@[leanto]`)
function with the specs of the proof modules that mention it, the checks its
entry point runs, and (M2, M3) explorations and assumption kits. Everything
here is computed; nothing is written by hand and nothing claims anything the
checks of `Leanto.Specs.check` do not.

## What "mentions" means (the reach, a decision)

A spec's statement is scanned as an expression. A function is mentioned
**directly** if its constant occurs; **through a helper** if it occurs in the
body of a definition (or an inductive predicate's constructor types) that
lives in one of the spec modules and that the statement reaches. The scan
follows such definitions transitively, the whole spec module's, and stops at
every definition outside the spec modules and at every `@[leanto]` function
(it does not unfold a function's body: a spec about `step` is not listed for
the `apply` that `step` calls). The module that holds the function may itself
be a spec module (a fixture that states its own specs): its `@[leanto]`
functions are still never unfolded.

## Position

Where the function occurs decides what the spec says of it: in the
**conclusion** (after the leading `∀`s and the hypotheses of `→`), the spec
constrains it (`position = result`); only in a **hypothesis** (`f x = y → …`,
a binder's type, the arguments of a hypothesis predicate), the spec assumes it
and says nothing of it (`position = assumes`). A helper reached from a
hypothesis keeps the hypothesis position, whatever the helper's own shape. A
spec that mentions a function in both is a result.

A helper applied to arguments is read with its arguments in place (its body,
beta-reduced), so a function passed to it takes the position the helper gives
that argument: `Implies (f x = y) Q`, with `def Implies (a b : Prop) := a →
b`, assumes `f` exactly as `f x = y → Q` does. `¬ p` is `p → False`: `p` is a
hypothesis. (Past `inlineBudget` such expansions a helper is read once, its
arguments in the caller's position, as before: very large spec modules only.)
-/

namespace Leanto.Contract

open Lean Meta Leanto.Specs

/-- Where a scan found each exported function (and the first helper it went
through), and what it reached. -/
structure Mentions where
  result : Std.HashMap Name (Option Name) := {}
  hyp : Std.HashMap Name (Option Name) := {}
  seen : Std.HashSet (Name × Bool) := {}
  /-- Every constant of the statement outside the conclusion (assumption kits, below). -/
  hypConsts : Std.HashSet Name := {}
  /-- Helper applications read with their arguments in place so far. -/
  inlined : Nat := 0

/-- How many helper applications one statement's scan expands in place. -/
def inlineBudget : Nat := 20000

/-- Scan `e` (a spec's statement or a helper's body). `hyp`: it is in a
hypothesis. `via`: the helper being unfolded. -/
partial def scan (env : Environment) (isFn unfold : Name → Bool) (e : Expr) (hyp : Bool)
    (via : Option Name) : StateM Mentions Unit := do
  match e with
  | .const c _ =>
    if isFn c then
      modify fun s =>
        if hyp then { s with hyp := if s.hyp.contains c then s.hyp else s.hyp.insert c via }
        else { s with result := if s.result.contains c then s.result else s.result.insert c via }
    else
      if hyp then modify fun s => { s with hypConsts := s.hypConsts.insert c }
      if unfold c && !(← get).seen.contains (c, hyp) then
        modify fun s => { s with seen := s.seen.insert (c, hyp) }
        match env.find? c with
        | some (.defnInfo d) => scan env isFn unfold d.value hyp (via.orElse fun _ => some c)
        | some (.inductInfo i) =>
          for ctor in i.ctors do
            if let some ci := env.find? ctor then
              scan env isFn unfold ci.type true (via.orElse fun _ => some c)
        | _ => pure ()
  | .app f a =>
    match e.getAppFn with
    | .lam .. => scan env isFn unfold e.headBeta hyp via
    | .const ``Not _ =>
      -- `¬ p` is `p → False`
      for x in e.getAppArgs do scan env isFn unfold x true via
    | .const c _ =>
      let s ← get
      match (if isFn c || !unfold c || s.inlined ≥ inlineBudget then none else env.find? c) with
      | some (.defnInfo d) =>
        -- a helper with its arguments in place: each takes the position the helper gives it
        modify fun s => { s with inlined := s.inlined + 1, hypConsts := if hyp then s.hypConsts.insert c else s.hypConsts }
        scan env isFn unfold (d.value.beta e.getAppArgs) hyp (via.orElse fun _ => some c)
      | _ =>
        -- not unfolded (a public function, a helper from outside the spec
        -- modules, `LE.le`, `ite`): its `Prop` arguments may be hypotheses
        -- (`OutImplies p q := p → q`), so they are read as ones (Kits.propArgIsHyp)
        scan env isFn unfold e.getAppFn hyp via
        for x in e.getAppArgs, i in [0:e.getAppNumArgs] do
          scan env isFn unfold x (hyp || Kits.propArgIsHyp env c i) via
    | _ => scan env isFn unfold f hyp via; scan env isFn unfold a hyp via
  | .forallE _ d b _ => scan env isFn unfold d true via; scan env isFn unfold b hyp via
  | .lam _ d b _ => scan env isFn unfold d hyp via; scan env isFn unfold b hyp via
  | .letE _ t v b _ =>
    -- the value takes the position of each of its uses (`let p := (h n = m); p → …`)
    scan env isFn unfold t true via; scan env isFn unfold (b.instantiate1 v) hyp via
  | .mdata _ b => scan env isFn unfold b hyp via
  | .proj _ _ b => scan env isFn unfold b hyp via
  | _ => pure ()

/-- `Specs.Money` → `Specs/Money.lean`: where a module's file is, relative to the project root. -/
def moduleFile (m : Name) : String := "/".intercalate (m.components.map toString) ++ ".lean"

/-- The spec's declaration line and column (1-based line, 1-based column). -/
def declPos (n : Name) : CoreM (Nat × Nat) := do
  match ← findDeclarationRanges? n with
  | some r => return (r.range.pos.line, r.range.pos.column + 1)
  | none => return (0, 0)

/-- What the analysis found, and what must fail `gen --proofs`. -/
structure Analysis where
  /-- One entry per (function, spec) pair. -/
  refs : Array (Name × SpecRef) := #[]
  /-- `file:line:col: error: …` for each listed spec with no proof, a `sorry`
  or a non-standard axiom (a spec is listed when it mentions a public
  function). -/
  problems : Array String := #[]
  /-- The spec modules a record or kit refers to (reach), for later milestones. -/
  mentions : Array (Name × Mentions) := #[]
  /-- A warning per mentioning spec whose proved statement says nothing
  (Leanto.Vacuous): printed, never a failure. -/
  warnings : Array String := #[]

/-- The specs of `r` that mention one of `fns`, as references; `specMods`
holds the modules of the specs and their helpers. -/
def analyze (r : Report) (fns : Std.HashSet Name) (specMods : Name → Bool) : CoreM Analysis := do
  let env ← getEnv
  let isFn := fns.contains
  let unfold (c : Name) : Bool := !fns.contains c && specMods (moduleOf env c)
  let mut out : Analysis := {}
  for s in r.specs do
    let some (.defnInfo d) := env.find? s.name | continue
    let m := (scan env isFn unfold d.value false none).run {} |>.2
    if m.result.isEmpty && m.hyp.isEmpty then continue
    let (line, col) ← declPos s.name
    let file := moduleFile s.module
    let loc := s!"{file}:{line}:{col}"
    let why : Option String := match s.status with
      | .missing => some "no theorem has this spec as its type (or mark the spec @[leanto_unproved])"
      | .sorry => some s!"its proof {s.proof.getD .anonymous} depends on sorryAx"
      | .badAxioms axs => some s!"its proof {s.proof.getD .anonymous} depends on non-standard axioms: {axs.toList}"
      | _ => none
    if let some w := why then
      out := { out with problems := out.problems.push s!"{loc}: error: {s.name}: {w}" }
    -- M3 (Leanto/ContractKits.lean): a proof that takes an assumption kit's
    -- `Faults`, or an unresolved environment hypothesis, is never plain "proved"
    let (kits, unresolved) ← (Kits.assumptionsOf unfold d.value).run'
    let assumed := !kits.isEmpty || !unresolved.isEmpty
    let status := match s.status with
      | .unproved => Status.testedOnly
      | _ => if assumed then Status.provedUnderAssumptions else Status.proved
    let mk (via : Option Name) (pos : Position) : SpecRef :=
      { name := s.name.toString, file, line, status, position := pos, via := via.map toString,
        vacuous := s.vacuous,
        axioms := s.axioms.map toString, proof := s.proof.map toString, kits, unresolved }
    if let some why := s.vacuous then
      let w := s!"{loc}: warning: {s.name}: proved, but vacuous: {why}; it constrains nothing"
      out := { out with warnings := out.warnings.push w }
    for (f, via) in m.result.toList do
      out := { out with refs := out.refs.push (f, mk via .result) }
    for (f, via) in m.hyp.toList do
      unless m.result.contains f do
        out := { out with refs := out.refs.push (f, mk via .assumes) }
    out := { out with mentions := out.mentions.push (s.name, m) }
  -- stable order: by function, then spec
  let refs := out.refs.qsort fun a b => a.1.lt b.1 || (a.1 == b.1 && a.2.name < b.2.name)
  return { out with refs, problems := out.problems.qsort (· < ·) }

/-! ## What the entry point checks

The list below is the only place that says which arguments a generated
entry point range-checks; the contract block and `leanto contract` are
printed from it. The backends' own checks are generated per type, so the
list is pinned to them by `tests/contract/drift.py`, which generates a
fixture in all six languages and looks for each listed check at the entry
point of its languages (and for none elsewhere). Only a `Nat53`/`Int53`
argument is listed: it is the one range check every language but Rust runs on
a plain parameter. Fin bounds, `Vector` sizes and proof fields of a
*parameter* are not checked at the call by any language (the signature loses
them: `FnDecl.requires`), so they are listed as not checked. -/

def entryChecks (f : IR.FnDecl) : Array ArgCheck :=
  let used := IR.countBlock none {} f.body
  f.params.toArray.filterMap fun (n, t) =>
    match t with
    | .bounded signed =>
      some { param := n, what := if signed then "an Int53 (magnitude below 2^53)" else "a Nat53 (below 2^53)",
             langs := (Backend.Common.n53CheckLangs (used.contains n)).toArray }
    | _ => none

/-- The refinement of a field, in words. -/
partial def refineText : IR.Refine → String
  | .plain => ""
  | .fin n => s!"Fin {n}"
  | .vector n e => s!"a vector of {n}" ++ (if e.isPlain then "" else s!" of ({refineText e})")
  | .args rs => ", ".intercalate (rs.filter (!·.isPlain) |>.map refineText)

/-- The argument types that carry a refinement: a proof field, a `Fin` or
`Vector` field, in the structures and inductives a parameter reaches. These
are checked by the JSON decoders in every language; a value the host builds
itself is checked only in some languages (TypeScript at the call; Rust's,
Go's and Java's public fields and constructors do not), so the contract
claims the decoders only (docs/limitations.md). -/
def refinedTypes (mods : Array IR.Module) (f : IR.FnDecl) : Array String := Id.run do
  let decls : Std.HashMap Name IR.TypeDecl := mods.foldl (init := {}) fun m md =>
    md.types.foldl (fun m d => m.insert d.name d) m
  let invs : Array IR.Invariant := mods.flatMap (·.invariants.toArray)
  let notes (d : IR.TypeDecl) : List String :=
    let fieldNotes (fs : List IR.Field) := fs.filterMap fun fd =>
      if fd.refine.isPlain then none else some s!"{fd.name} : {refineText fd.refine}"
    let own := match d with
      | .struct _ _ fs => fieldNotes fs
      | .union _ _ cs => cs.flatMap (fieldNotes ·.fields)
      | .enum .. => []
    let inv := (invs.filter (·.type == d.name)).toList.map fun i => s!"{i.field} : {i.prop}"
    own ++ inv
  let mut out : Array String := #[]
  for (p, t) in f.params do
    -- the types reachable from the parameter, each once
    let mut todo := t.names
    let mut seen : Std.HashSet Name := {}
    let mut found : Array String := #[]
    let mut fuel := 200
    while !todo.isEmpty && fuel > 0 do
      fuel := fuel - 1
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      if let some d := decls[n]? then
        let ns := notes d
        unless ns.isEmpty do found := found.push s!"{n} ({"; ".intercalate ns})"
        todo := todo ++ (match d with
          | .struct _ _ fs => fs.flatMap (·.ty.names)
          | .union _ _ cs => cs.flatMap (·.fields.flatMap (·.ty.names))
          | .enum .. => [])
    unless found.isEmpty do out := out.push s!"`{p}`: {", ".intercalate found.toList}"
  return out

/-- The parameters of the public functions whose Lean type carries a
refinement the IR loses and no entry point checks: `Fin`, `Vector` and
subtypes anywhere in a parameter's type (`FnDecl.requires` has only the
top-level `Fin` and subtype ones; both are listed once). -/
def refinedParams (fns : Array Name) : MetaM (Std.HashMap Name (Array String)) := do
  let mut out : Std.HashMap Name (Array String) := {}
  for n in fns do
    let some ci := (← getEnv).find? n | continue
    try
      let ls ← forallTelescope ci.type fun xs _ => do
        let mut ls : Array String := #[]
        for x in xs do
          let d ← x.fvarId!.getDecl
          if d.binderInfo.isInstImplicit then continue
          let t ← instantiateMVars d.type
          if (← isProp t) then continue
          let hit := (t.find? fun e => e.isConstOf ``Vector || e.isConstOf ``Fin || e.isConstOf ``Subtype).isSome
          -- on one line: `ppExpr` wraps a long type, and the block's lines are comments
          let ty := (toString (← ppExpr t)).replace "\n" " "
          let ty := " ".intercalate ((ty.splitOn " ").filter (· != ""))
          if hit then ls := ls.push s!"{d.userName.eraseMacroScopes} : {ty}"
        return ls
      out := out.insert n ls
    catch _ => pure ()
  return out

/-- Assemble every public function's contract. `refs` come from `analyze`. -/
def build (mods : Array IR.Module) (refs : Array (Name × SpecRef))
    (refined : Std.HashMap Name (Array String) := {})
    (explored : Name → Array ExploredRef := fun _ => #[]) : Array FnContract := Id.run do
  let mut out := #[]
  for m in mods do
    for f in m.fns do
      unless f.exported do continue
      let specs := (refs.filter (·.1 == f.name)).map (·.2)
      out := out.push {
        fn := f.name.toString
        source := match f.source with | some l => s!"{l.file}:{l.line}" | none => ""
        checked := entryChecks f
        notChecked := f.requires.toArray ++ ((refined.getD f.name #[]).filter fun r =>
          !f.requires.contains r && !f.requires.any fun q => (q.splitOn " : ").head? == (r.splitOn " : ").head?)
        refinedTypes := refinedTypes mods f
        specs
        explored := explored f.name }
  return out

/-- Attach the contracts to the functions of `mods` (what the backends print). -/
def attach (mods : Array IR.Module) (cs : Array FnContract) : Array IR.Module :=
  let byName : Std.HashMap String FnContract := cs.foldl (fun m c => m.insert c.fn c) {}
  mods.map fun m => { m with fns := m.fns.map fun f =>
    if f.exported then { f with contract := byName[f.name.toString]? } else f }

/-- Whether a function has no constraining spec of the strength `gate` asks
for its own status (`one`: proved or under assumptions; `any`: also
tested-only and explorations). `all` asks for this too, and more (`lacking`). -/
def FnContract.noSpec (c : FnContract) (gate : Gate) : Bool :=
  match c.status with
  | none => true
  | some s => !(s.rank ≤ (if gate == .one || gate == .all then Status.provedUnderAssumptions.rank else Status.testedOnly.rank))

/-- Functions that `--require-spec` (`gate`) fails. `all` adds: a spec that
mentions the function and is not a proof (`SpecRef.isProof`): tested only,
proved under assumptions, or vacuous. Explorations are not specs and do not
count for `all`. -/
def lacking (cs : Array FnContract) (gate : Gate) : Array FnContract :=
  cs.filter fun c => c.noSpec gate || (gate == .all && c.specs.any fun s => !s.isProof)

/-- The contracts as JSON (`leanto contract`'s output). -/
def toJson (modName : String) (cs : Array FnContract) : Json :=
  Json.mkObj [("module", Json.str modName),
    ("functions", Json.arr (cs.map FnContract.toJson))]

/-- Markdown for a review (`leanto contract --md`). -/
def render (modName : String) (cs : Array FnContract) : String := Id.run do
  let mut out := s!"# Contracts of `{modName}`\n\n"
  for c in cs do
    out := out ++ s!"## `{c.fn}`{if c.source.isEmpty then "" else s!" ({c.source})"}: {c.statusLabel}\n\n"
    for l in (Backend.Common.contractLinesOf c (cap := false)).drop 1 do
      out := out ++ s!"- {l.trimAscii}\n"
    out := out ++ "\n"
  return out

end Leanto.Contract
