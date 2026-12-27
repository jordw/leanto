import Lean
import Leanto.Vacuous

/-!
# Specs ↔ Proofs

A *spec* is a definition of type `Prop` whose name has a `Spec` component
(`Examples.Money.Spec.roundTrip`), in a spec module (`Specs/`). Its *proof*
is a theorem whose type is exactly that constant
(`theorem Examples.Money.roundTrip : Spec.roundTrip`).

`check` pairs them and reports, per spec: proved (with the axioms the proof
uses), `sorry` (the proof depends on `sorryAx`), non-standard axioms, or
missing. A spec deliberately left unproved (checked by tests only, the
"tested" tier) is marked `@[leanto_unproved]` in the spec file: it is listed,
not an error. Theorems in the checked proof modules that use `sorryAx` or
non-standard axioms are errors too.

A proved spec whose statement says nothing (`Leanto.Vacuous`: `True`, `x = x`,
`P → P`) is a warning: listed under `warning`, never a failure.

Used by `leanto check`, `leanto summary` and `#leanto_check_specs`
(Proofs/Axioms.lean, so `lake build` fails on a `sorry`).
-/

namespace Leanto.Specs

open Lean Elab Command

initialize unprovedAttr : TagAttribute ←
  registerTagAttribute `leanto_unproved
    "a `Spec.*` that is deliberately not proved (checked by tests only); `leanto check` lists it without failing"

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

inductive Status
  | proved
  /-- Marked `@[leanto_unproved]` and no proof. -/
  | unproved
  | missing
  | sorry
  /-- The proof uses these axioms beyond the standard three (not `sorryAx`). -/
  | badAxioms (axs : Array Name)
  /-- Every non-standard axiom has `native_decide`'s shape (by name and
  type, in `check`): still a failure (it is not kernel-checked, so it is
  not `proved` above), but reported for what it is. -/
  | nativeDecide (axs : Array Name)
  deriving Inhabited, BEq

def Status.ok : Status → Bool
  | .proved | .unproved => true
  | _ => false

def Status.label : Status → String
  | .proved => "proved"
  | .unproved => "not proved (tested only)"
  | .missing => "missing"
  | .sorry => "sorry"
  | .badAxioms axs => s!"non-standard axioms: {", ".intercalate (axs.toList.map toString)}"
  | .nativeDecide _ => "proved by native_decide (compiler-trusted)"

structure SpecInfo where
  name : Name
  module : Name
  proof : Option Name
  axioms : Array Name
  status : Status
  /-- Why a proved statement says nothing (Leanto.Vacuous), if it does: a warning. -/
  vacuous : Option String := none
  deriving Inhabited

structure Report where
  specs : Array SpecInfo
  /-- Theorems of the proof modules (not proofs of a spec) using `sorryAx` or
  non-standard axioms, with those axioms. -/
  badTheorems : Array (Name × Array Name)

def Report.ok (r : Report) : Bool :=
  r.specs.all (·.status.ok) && r.badTheorems.isEmpty

def isSpecName (n : Name) : Bool :=
  !n.isInternalDetail && n.components.dropLast.contains `Spec

/-- The module that defines `n` (the main module for a local declaration). -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => env.mainModule

def statusOf (axs : Array Name) : Status :=
  if axs.contains ``sorryAx then .sorry
  else
    let bad := axs.filter (· ∉ standardAxioms)
    if bad.isEmpty then .proved else .badAxioms bad

/-- Whether `ax` has the shape of an axiom `native_decide` generated,
on this toolchain: the name ends `._native.native_decide.ax_…`, the
type is `@Eq Bool (@Decidable.decide p inst) true` with `p` and `inst`
closed and no level parameters. (Shape only: whether `decide p` is
really `true`, and any provenance condition, is `leanto check`'s
machine-certificate exemption in `Leanto/Cli/Main.lean`; a forged axiom of
this shape still fails a spec, it is only labelled alike.) -/
def isNativeDecideShape (ax : Name) : CoreM Bool := do
  let some (.axiomInfo ci) := (← getEnv).find? ax | return false
  let .str (.str (.str _ "_native") "native_decide") last := ax | return false
  if !last.startsWith "ax_" then return false
  let .app (.app (.app (.const ``Eq [_]) (.const ``Bool [])) lhs) (.const ``Bool.true []) :=
    ci.type.consumeMData | return false
  let .app (.app (.const ``Decidable.decide []) p) inst := lhs | return false
  let closed (e : Expr) := !e.hasLooseBVars && !e.hasFVar && !e.hasMVar && !e.hasLevelParam
  return ci.levelParams.isEmpty && closed p && closed inst

/-- `statusOf`, refined: a `.badAxioms` whose every axiom has
`native_decide`'s shape is `.nativeDecide` (still not `ok`). -/
def statusOfChecked (axs : Array Name) : CoreM Status := do
  match statusOf axs with
  | .badAxioms bad =>
    let mut allNative := true
    for ax in bad do
      unless ← isNativeDecideShape ax do
        allNative := false
        break
    return if allNative then .nativeDecide bad else .badAxioms bad
  | st => return st

/-- Universe levels that are distinct parameters: a constant used at them
is used at full generality. -/
def generalLevels (ls : List Level) : Bool :=
  ls.all (·.isParam) && (ls.eraseDups.length == ls.length)

/-- The vacuity of a spec's statement (`Leanto.Vacuous.reason`), if the
spec is defined here. -/
def vacuousOf (n : Name) : CoreM (Option String) := do
  match (← getEnv).find? n with
  | some (.defnInfo d) => (Vacuous.reason d.value).run'
  | _ => pure none

/-- Pair the specs of `specModule`s with theorems anywhere in the environment;
check the axioms of those and of every theorem in `proofModule`s. -/
def check (specModule proofModule : Name → Bool) : CoreM Report := do
  let env ← getEnv
  let theirs := env.header.moduleNames.map fun m => (specModule m, proofModule m)
  -- whether `n` is in a module of the specs, and in one of the proofs
  let place (n : Name) : Bool × Bool := match env.getModuleIdxFor? n with
    | some i => theirs[i.toNat]!
    | none => (specModule env.mainModule, proofModule env.mainModule)
  let (specs, proofsOf, others) := env.constants.fold (init := ((#[], {}, #[]) : Array Name × Std.HashMap Name (Array Name) × Array Name))
    fun (specs, proofsOf, others) n ci => match ci with
    | .defnInfo d =>
      (if d.type.consumeMData == .sort .zero && (place n).1 && isSpecName n then specs.push n else specs, proofsOf, others)
    | .thmInfo t =>
      -- the spec itself, at universe parameters of the theorem's own (a
      -- proof at `Spec.p.{0}` proves one instance of a polymorphic spec)
      let proofsOf := match t.type.consumeMData with
        | .const s ls => if generalLevels ls then proofsOf.insert s ((proofsOf.getD s #[]).push n) else proofsOf
        | _ => proofsOf
      (specs, proofsOf, if (place n).2 && !n.isInternalDetail then others.push n else others)
    | _ => (specs, proofsOf, others)
  let specs := specs.qsort Name.lt
  let mut infos := #[]
  -- the proof reported for each spec; every other theorem of the proof
  -- modules, a second proof of a spec among them, is checked on its own
  let mut proofs : NameSet := {}
  for s in specs do
    let candidates := (proofsOf.getD s #[]).qsort Name.lt
    -- several proofs: report the best one
    let mut best : Option (Name × Array Name × Status) := none
    for p in candidates do
      let axs ← collectAxioms p
      let st ← statusOfChecked axs
      if best.isNone || (st.ok && !(best.map (·.2.2.ok)).getD false) then
        best := some (p, axs, st)
    if let some (p, _) := best then proofs := proofs.insert p
    let vacuous : Option String ← match best with
      | some (_, _, .proved) => vacuousOf s
      | _ => pure none
    let info : SpecInfo := match best with
      | some (p, axs, st) =>
        { name := s, module := moduleOf env s, proof := p, axioms := axs, status := st,
          vacuous }
      | none =>
        { name := s, module := moduleOf env s, proof := none, axioms := #[],
          status := if unprovedAttr.hasTag env s then .unproved else .missing }
    infos := infos.push info
  let mut bad := #[]
  for t in others.qsort Name.lt do
    unless proofs.contains t do
      let axs ← collectAxioms t
      let b := axs.filter (· ∉ standardAxioms)
      unless b.isEmpty do bad := bad.push (t, b)
  return { specs := infos, badTheorems := bad }

/-- One line per problem (empty when the report is clean). -/
def Report.problems (r : Report) : Array String := Id.run do
  let mut out := #[]
  for s in r.specs do
    match s.status with
    | .missing => out := out.push s!"{s.name}: no theorem has this spec as its type (or mark the spec @[leanto_unproved])"
    | .sorry => out := out.push s!"{s.name}: its proof {s.proof.getD .anonymous} depends on sorryAx"
    | .badAxioms axs => out := out.push s!"{s.name}: its proof {s.proof.getD .anonymous} depends on non-standard axioms: {axs.toList}"
    | .nativeDecide axs => out := out.push s!"{s.name}: its proof {s.proof.getD .anonymous} is proved by native_decide (compiler-trusted), not kernel-checked: {axs.toList}"
    | _ => pure ()
  for (t, axs) in r.badTheorems do
    out := out.push s!"{t}: depends on {if axs.contains ``sorryAx then "sorryAx" else s!"non-standard axioms: {axs.toList}"}"
  return out

/-- `leanto check`'s output: one line per spec, then the problems. -/
def Report.render (r : Report) : String := Id.run do
  let mut out := ""
  for s in r.specs do
    let proof := match s.proof with | some p => s!" ({p})" | none => ""
    out := out ++ s!"{if s.status.ok then "ok  " else "FAIL"} {s.name}: {s.status.label}{proof}\n"
  let count (p : Status → Bool) := (r.specs.filter (p ·.status)).size
  out := out ++ s!"{r.specs.size} specs: {count (· == .proved)} proved, {count (· == .unproved)} not proved (tested only), " ++
    s!"{count (· == .sorry)} sorry, {count (· matches .badAxioms _ | .nativeDecide _)} non-standard axioms, {count (· == .missing)} missing\n"
  -- warnings: a proved spec that says nothing (not a problem: `ok` is unchanged)
  let warns := r.specs.filterMap fun s => s.vacuous.map fun why => s!"{s.name}: proved, but vacuous: {why}"
  unless warns.isEmpty do
    out := out ++ s!"\n{warns.size} warning(s):\n" ++ "\n".intercalate (warns.toList.map ("  warning: " ++ ·)) ++ "\n"
  let probs := r.problems
  unless probs.isEmpty do
    out := out ++ s!"\n{probs.size} problem(s):\n" ++ "\n".intercalate (probs.toList.map ("  " ++ ·)) ++ "\n"
  return out

/-- Module names in `prefixes` (a name and everything under it). -/
def underAny (prefixes : Array Name) (m : Name) : Bool :=
  prefixes.any (·.isPrefixOf m)

/-- `#leanto_check_specs Specs Proofs`: fail unless every spec of the imported
modules under `Specs` has a proof and no proof (nor theorem of the modules
under `Proofs`) uses `sorryAx` or a non-standard axiom. -/
elab "#leanto_check_specs " specs:ident proofs:ident : command => do
  let r ← liftCoreM <| check (underAny #[specs.getId]) (underAny #[proofs.getId])
  let probs := r.problems
  unless probs.isEmpty do
    throwError "{"\n".intercalate probs.toList}"

end Leanto.Specs
