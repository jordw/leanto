import Lean
import Leanto.Machine
import Leanto.MachineTags
import Leanto.Specs

/-!
# The trust gate of `leanto check` and `leanto machines check`

A machine's verdict is only as good as what the search runs and what
the kernel was shown. Before a machine runs, both commands call
`MachineGate.refusal` and refuse it (exit 1, named reason) when:

* **compiled ≠ kernel.** A constant reachable from the machine
  (its `step`, `canon`, invariants, `settled`, inputs, `init`, liveness,
  and the `BEq`/`Hashable`/`EncodeJson`/`LawfulBEq` instances used) outside
  `Init`/`Std`/`Lean`/`Leanto` has `@[implemented_by]`, `@[extern]`, a
  `@[csimp]` lemma of the project, or is `opaque` (a `partial def` is
  the one allowed form: its `_unsafe_rec` is Lean's own). Kernel proofs
  (a `provedSymmetry`, the certificates) are about the definitions the
  kernel sees, the search runs the compiled code: the two must be the
  same function.
* **an unsound instance.** The `LawfulBEq` instances for the state and
  input types, and the `BEq`/`Hashable` instances, must rest on the
  standard axioms alone (no `sorry`, no axiom of an imported module). A
  `native_decide` axiom is not accepted here: those are for certificate
  theorems (`Cli.exemptTheorems`); an instance has no use for one.
* **both or neither.** A declaration is a `@[leanto_machine]` or a
  `@[leanto_mutant]`, not both, and a mutant's `of` is a different,
  tagged, non-mutant machine.
-/
open Lean Meta

namespace Leanto.MachineGate

/-- Modules whose constants are the toolchain's and leanto's own. -/
def trustedRoots : List Name := [`Init, `Std, `Lean, `Leanto]

def isTrusted (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => trustedRoots.contains (env.header.moduleNames[i.toNat]!).getRoot
  | none => false

/-- The constants a compiled run of `roots` can reach: every constant
mentioned by the value of a definition or opaque, followed through
everything that is not trusted (types, theorems and constructors do not
run). Returns the reached constants, trusted ones included (not
followed). -/
partial def reach (env : Environment) (roots : Array Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  let mut todo := roots.toList
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      out := out.push n
      if isTrusted env n then continue
      let body? : Option Expr := match env.find? n with
        | some (.defnInfo v) => some v.value
        | some (.opaqueInfo v) => some v.value
        | _ => none
      if let some b := body? then
        todo := (b.foldConsts #[] fun c cs => cs.push c).toList ++ todo
      if let some t := Compiler.getImplementedBy? env n then todo := t :: todo
  return out

/-- Why `n`'s compiled code may differ from its kernel definition, if so. -/
def divergence? (env : Environment) (n : Name) : Option String :=
  let csimp := (Compiler.CSimp.ext.getState env).map.find? n
  match csimp with
  | some e =>
    if !isTrusted env e.thmName then
      some s!"a project `@[csimp]` lemma ({e.thmName}) replaces it with {e.toDeclName} in compiled code"
    else none
  | none =>
  if isTrusted env n then none else
  match Compiler.getImplementedBy? env n with
  | some t =>
    if t == n ++ `_unsafe_rec then none
    -- Lean's own: the compiled form of an inductive's generated `ctorIdx`
    else if t == n ++ `_impl && n.getString! == "ctorIdx" && (env.find? n.getPrefix).any (·.isInductive) then none
    else some s!"it is `@[implemented_by {t}]`: compiled code runs {t}, not the definition the kernel sees"
  | none =>
  if isExtern env n then some "it is `@[extern]`: compiled code runs foreign code, not the definition the kernel sees"
  else match env.find? n with
    | some (.opaqueInfo _) => some "it is `opaque`: the kernel sees no definition, compiled code runs its value"
    | _ => none

/-- The axioms an expression rests on. -/
def axiomsOfExpr (e : Expr) : CoreM (Array Name) := do
  let mut out : Array Name := #[]
  for c in e.getUsedConstants do
    for a in ← collectAxioms c do
      unless out.contains a do out := out.push a
  return out

/-- The instances the search and the soundness theorems assume, by label
(`LawfulBEq` of a `BEq` with none is `False`, a sentinel `refusal` reports). -/
def instanceTerms (decl : Name) : MetaM (Array (String × Expr)) := do
  let env ← getEnv
  let some ci := env.find? decl | return #[]
  let ty ← whnfR ci.type
  unless ty.isAppOf ``Leanto.Machine && ty.getAppNumArgs == 2 do return #[]
  let σ := ty.getArg! 0
  let ι := ty.getArg! 1
  let mut out : Array (String × Expr) := #[]
  for ty in [σ, ι] do
    let inst? ← try synthInstance? (← mkAppM ``BEq #[ty]) catch _ => pure none
    match inst? with
    | none => pure ()
    | some b =>
      out := out.push (s!"BEq {ty}", b)
      let law? ← try synthInstance? (← mkAppOptM ``LawfulBEq #[some ty, some b]) catch _ => pure none
      match law? with
      | some l => out := out.push (s!"LawfulBEq {ty}", l)
      | none => out := out.push (s!"LawfulBEq {ty} (none for the BEq the search uses)", Expr.const ``False [])
  match (← try synthInstance? (← mkAppM ``Hashable #[σ]) catch _ => pure none) with
  | some h => out := out.push (s!"Hashable {σ}", h)
  | none => pure ()
  return out

/-- The reason `decl` (whose entry is `entry`) must be refused, or `none`.
Checks the compiled/kernel agreement, the instances' axioms and the
machine/mutant tags. -/
def refusal (env : Environment) (decl : Name) : CoreM (Option String) := do
  -- tags
  let isMachine := (Leanto.machineAttr.getParam? env decl).isSome
  match Leanto.mutantInfo? env decl with
  | some info =>
    if isMachine then
      return some s!"`{decl}` is tagged both @[leanto_machine] and @[leanto_mutant]: a declaration is one or the other (a mutant's verdict is inverted)"
    let of := info.ofName.toName
    if of == decl then
      return some s!"mutant `{decl}` is `of` itself: a mutant breaks a different machine"
    if (Leanto.machineAttr.getParam? env of).isNone then
      return some s!"mutant `{decl}`: `of := {of}` is not tagged @[leanto_machine]"
    if (Leanto.mutantInfo? env of).isSome then
      return some s!"mutant `{decl}`: `of := {of}` is itself a mutant"
  | none => pure ()
  -- compiled code = kernel definitions
  let entry := Leanto.Machine.entryName decl
  let all := reach env #[decl, entry]
  for n in all do
    if let some why := divergence? env n then
      return some s!"`{n}`, used by the machine, may run other code than the kernel checks: {why}"
  -- instances rest on the standard axioms only
  let insts ← (instanceTerms decl).run'
  for (what, inst) in insts do
    if inst.isConstOf ``False then
      return some s!"no `{what}`: the checker's soundness needs a LawfulBEq for the BEq it runs"
    for n in reach env (inst.getUsedConstants) do
      if let some why := divergence? env n then
        return some s!"`{n}`, in the `{what}` instance, may run other code than the kernel checks: {why}"
    let axs ← axiomsOfExpr inst
    let bad := axs.filter (fun a => !Leanto.Specs.standardAxioms.contains a)
    unless bad.isEmpty do
      let on := if bad.contains ``sorryAx then "`sorry`" else s!"non-standard axioms {bad.toList}"
      return some (s!"the `{what}` instance rests on {on}: " ++
        "an instance that tells states apart wrongly can hide a failing state (only the standard axioms are accepted for the instances the search relies on)")
  return none

end Leanto.MachineGate
