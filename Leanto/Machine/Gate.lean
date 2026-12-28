import Lean
import Leanto.Machine
import Leanto.Machine.Tags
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
* **an unsound instance.** The `LawfulBEq` instances for the state and
  input types, and the `BEq`/`Hashable` instances, as the machine's entry
  captured them at its declaration (never looked up again: they may have
  been `scoped` or local there), must rest on the standard axioms alone (no `sorry`, no axiom of an imported module). A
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

/-- The instances the search and the soundness theorems assume, by label,
exactly as the machine's entry captured them at its declaration (the `BEq`
and `Hashable` terms its `Machine.check` call is applied to, and the
`LawfulBEq` evidence `@[leanto_machine]` recorded for those very `BEq`
terms): never looked up again here, where a `scoped` or local instance may
be out of scope or another one found. `LawfulBEq` of a `BEq` with no
recorded evidence is `False`, a sentinel `refusal` reports. `.error`: the
entry is not in the shape this gate can read, so the machine is refused
(fail closed). -/
def instanceTerms (decl : Name) : MetaM (Except String (Array (String × Expr))) := do
  let env ← getEnv
  let some ci := env.find? decl | return .ok #[]
  let ty ← whnfR ci.type
  unless ty.isAppOf ``Leanto.Machine && ty.getAppNumArgs == 2 do return .ok #[]
  let σ := ty.getArg! 0
  let ι := ty.getArg! 1
  let cannot (why : String) : Except String (Array (String × Expr)) :=
    .error s!"cannot validate the instances the machine's entry captured ({why}): the gate refuses what it cannot read"
  let some entry := env.find? (Leanto.Machine.entryName decl) | return cannot "it has no entry"
  let some v := entry.value? | return cannot "its entry has no value"
  let some app := v.find? fun e => e.isAppOf ``Leanto.Machine.check && e.getAppFn.isConst
    | return cannot "its entry does not call `Machine.check`"
  -- (an `abbrev` is the type that it stands for)
  let same (a b : Expr) : MetaM Bool := return a == b || (← withReducible (isDefEq a b))
  let mut beqs : Array Expr := #[]
  let mut hashes : Array Expr := #[]
  for a in app.getAppArgs do
    if a.hasLooseBVars then continue
    let t ← whnfR (← inferType a)
    if t.isAppOf ``BEq then beqs := beqs.push a
    else if t.isAppOf ``Hashable then hashes := hashes.push a
  unless beqs.size == 2 && hashes.size == 1 do
    return cannot "its `Machine.check` call has not exactly the BEq σ, BEq ι and Hashable σ instances"
  let mut out : Array (String × Expr) := #[]
  for (tyk, b, input) in [(σ, beqs[0]!, false), (ι, beqs[1]!, true)] do
    unless ← same ((← whnfR (← inferType b)).getArg! 0) tyk do
      return cannot "a BEq instance is for another type than the machine's"
    out := out.push (s!"BEq {tyk}", b)
    let nm := Leanto.Machine.lawfulName decl input
    let lawful? : Option Expr ← match env.find? nm with
      | some c =>
        let t ← whnfR c.type
        if t.isAppOf ``LawfulBEq && t.getAppNumArgs == 2 && (← same (t.getArg! 0) tyk) && t.getArg! 1 == b
        then pure (some (Expr.const nm [])) else pure none
      | none => pure none
    match lawful? with
    | some l => out := out.push (s!"LawfulBEq {tyk}", l)
    | none => out := out.push (s!"LawfulBEq {tyk} (none for the BEq the search uses)", Expr.const ``False [])
  unless ← same ((← whnfR (← inferType hashes[0]!)).getArg! 0) σ do
    return cannot "the Hashable instance is for another type than the state's"
  out := out.push (s!"Hashable {σ}", hashes[0]!)
  return .ok out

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
  let insts ← match ← (instanceTerms decl).run' with
    | .ok insts => pure insts
    | .error why => return some why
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
