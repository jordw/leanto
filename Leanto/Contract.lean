import Lean
import Leanto.Specs
import Leanto.ContractText
import Leanto.ContractData
import Leanto.ContractKits
import Leanto.Attr

/-!
# Contracted exports: computing a function's contract

`leanto contract` and `leanto gen --proofs` pair each public (`@[leanto]`)
function with the specs of the proof modules that mention it, the checks its
entry point runs, and (M3) assumption kits. Everything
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
hypothesis. As a conclusion it is a result for the functions that each side of
`p`'s `∧` mentions: `¬ (f x = y)` and `¬ (f x = y ∧ f x = z)` say what `f`
never gives, but `¬ (f x = y ∧ ¬ Q)` is `f x = y → Q`, and `¬ (p ∧ ¬ p)` says nothing. (Past `inlineBudget` such expansions a helper is read once, its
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

/-- What `e` says is so together: the sides of `∧`, under `∃` too, and of those of a helper's body. -/
partial def parts (env : Environment) (isFn unfold : Name → Bool) (fuel : Nat) (e : Expr) : List Expr :=
  let e := e.consumeMData.headBeta
  if fuel == 0 then [e] else
  match e.getAppFnArgs with
  | (``And, #[a, b]) => parts env isFn unfold (fuel - 1) a ++ parts env isFn unfold (fuel - 1) b
  | (``Exists, #[t, .lam _ _ b _]) =>
    -- (`∃ h : p, q` is `p ∧ q`)
    (if (t.find? fun x => x.isConst && (isFn x.constName! || unfold x.constName!)).isSome then [t] else []) ++ parts env isFn unfold (fuel - 1) b
  | (c, args) => match (if e.getAppFn.isConst && !isFn c && unfold c then env.find? c else none) with
    | some (.defnInfo d) => parts env isFn unfold (fuel - 1) (d.value.beta args)
    | _ => [e]

/-- `p`, and `¬ p` in `ps`: those are never so together, whatever they are about. -/
def contrary (ps : List Expr) : Bool :=
  let ps := ps.map fun e => e.consumeMData.headBeta
  ps.any fun p => match p.getAppFnArgs with
    | (``Not, #[q]) => ps.contains (q.consumeMData.headBeta)
    | (``Ne, #[t, a, b]) => ps.any fun q => match q.getAppFnArgs with | (``Eq, #[t', a', b']) => t == t' && ((a == a' && b == b') || (a == b' && b == a')) | _ => false
    | _ => false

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
      for x in e.getAppArgs do
        scan env isFn unfold x true via
        -- but it says of each function that all of `p`'s parts are about that these are never so together
        if !hyp then
          let ps := parts env isFn unfold 100 x
          unless contrary ps do
            let each ← ps.mapM (about 100)
            if let m :: more := each then
              for (f, v) in m do
                if more.all (·.any (·.1 == f)) then
                  modify fun s => { s with result := if s.result.contains f then s.result else s.result.insert f v }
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
where
  /-- The functions that `p` says something of: of `p ∨ q`, those that both do. (`p` alone may be what is so.) -/
  about (fuel : Nat) (p : Expr) : StateM Mentions (List (Name × Option Name)) := do
    match fuel, p.consumeMData.headBeta.getAppFnArgs with
    | fuel + 1, (``Or, #[a, b]) =>
      let a := (← (parts env isFn unfold 100 a).mapM (about fuel)).flatten
      let b := (← (parts env isFn unfold 100 b).mapM (about fuel)).flatten
      return a.filter fun (f, _) => b.any (·.1 == f)
    | _, _ =>
      let (_, m) := (scan env isFn unfold p false via).run { inlined := (← get).inlined }
      modify fun s => { s with inlined := m.inlined }
      return m.result.toList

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
      | .nativeDecide axs => some s!"its proof {s.proof.getD .anonymous} is proved by native_decide (compiler-trusted), not kernel-checked: {axs.toList}"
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

/-- The specs that reach one of `fns` through a definition that isn't in the spec modules, and so don't count for it: for each such
function, the spec and the first such definition (`Escrow.workflow`, in Api.lean, whose `start` is the function). A definition is
followed as `scan` does it, but wherever it is, Lean's and leanto's own apart. -/
def reachedThrough (r : Report) (fns : List Name) (specMods : Name → Bool) : CoreM (List (Name × Name × Name)) := do
  let env ← getEnv
  let own (c : Name) : Bool := !([`Init, `Std, `Lean, `Leanto, `Lake].contains (moduleOf env c).getRoot)
  let mut out := []
  for s in r.specs do
    unless s.status.ok do continue
    let mut seen : Std.HashSet Name := {}
    let mut todo : List (Name × Option Name) := [(s.name, none)]
    while let (c, via) :: rest := todo do
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      if fns.contains c then
        if let some v := via then out := (c, s.name, v) :: out
        continue
      if Leanto.isTagged env c || !own c then continue
      let some (.defnInfo d) := env.find? c | continue
      let via := via.orElse fun _ => if specMods (moduleOf env c) then none else some c
      todo := (d.value.getUsedConstants.toList.map (·, via)) ++ todo
  return out.reverse

/-- The parameters of the public functions whose Lean type carries a
refinement that no entry point checks: `Fin`, `Vector` and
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

/-- The exports among `fns` that take no arguments (constants). -/
def constantFns (fns : Array Name) : MetaM (Std.HashSet Name) := do
  let mut out : Std.HashSet Name := {}
  for n in fns do
    let some ci := (← getEnv).find? n | continue
    let args ← forallTelescope ci.type fun xs _ => do
      let mut k := 0
      for x in xs do
        unless (← x.fvarId!.getDecl).binderInfo.isInstImplicit do k := k + 1
      return k
    if args == 0 then out := out.insert n
  return out

/-- Assemble every public function's contract: `fns` are the functions with
their source (`file:line`, or empty), in order. `refs` come from `analyze`. -/
def build (fns : Array (Name × String)) (refs : Array (Name × SpecRef))
    (refined : Std.HashMap Name (Array String) := {})
    (constants : Std.HashSet Name := {}) : Array FnContract :=
  fns.map fun (f, source) =>
    { fn := f.toString, source
      notChecked := refined.getD f #[]
      specs := (refs.filter (·.1 == f)).map (·.2)
      constant := constants.contains f }

/-- Whether a function has no constraining spec of the strength `gate` asks
for its own status (`one`: proved or under assumptions; `any`: also
tested-only). `all` asks for this too, and more (`lacking`). -/
def FnContract.noSpec (c : FnContract) (gate : Gate) : Bool :=
  match c.status with
  | none => true
  | some s => !(s.rank ≤ (if gate == .one || gate == .all then Status.provedUnderAssumptions.rank else Status.testedOnly.rank))

/-- Functions that `--require-spec` (`gate`) fails. `all` adds: a spec that
mentions the function and is not a proof (`SpecRef.isProof`): tested only,
proved under assumptions, or vacuous. -/
def lacking (cs : Array FnContract) (gate : Gate) : Array FnContract :=
  cs.filter fun c => !c.constant &&
    (c.noSpec gate || (gate == .all && c.specs.any fun s => !s.isProof))

end Leanto.Contract
