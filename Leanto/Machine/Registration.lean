import Lean
import Std.Data.HashSet
import Std.Data.HashMap
import Leanto.Json
import Leanto.JsonDecode
import Leanto.Workflow
import Leanto.Machine.Chunks
import Leanto.Machine.Check

namespace Leanto

/-! ## `@[leanto_machine]`: marking a machine for `leanto check` -/

/-- A machine with its types erased, for `leanto check`. -/
structure MachineEntry where
  /-- The tagged declaration. -/
  decl : String
  /-- Its docstring. -/
  description : String
  /-- Run the check (search + both certificate re-checks); the argument is
  whether the command line validated the machine's `provedSymmetry` proof
  (only then is the runtime audit skipped). -/
  run : Bool → Machine.Outcome
  /-- The machine's `provedSymmetry` name, if any: `leanto check`
  validates the named theorem (exactly `m.IsSymmetryOn Good canon`,
  standard axioms only) before running `run`, and refuses the machine
  if it does not validate. -/
  symmetryProof : Option String := none

namespace Machine

/-- Pack a machine for `leanto check`. -/
def pack [BEq σ] [BEq ι] [Hashable σ] [EncodeJson σ] [EncodeJson ι]
    (m : Machine σ ι) (decl description : String) : MachineEntry :=
  { decl, description, run := fun proofChecked => m.check decl proofChecked, symmetryProof := m.provedSymmetry }

end Machine

open Lean Elab Meta Term in
/-- The entry `@[leanto_machine]` defines for `decl`. -/
def Machine.entryName (decl : Name) : Name := decl.str "machineEntry"

open Lean in
/-- The evidence `@[leanto_machine]` records for the `LawfulBEq` instance of
the state (`false`) or input (`true`) type, at the declaration, for the very
`BEq` instance the entry captured: a definition whose type is
`LawfulBEq τ inst` (the trust gate audits exactly these; a machine declared
where an instance is `scoped` or local must be judged by what it captured,
not by what the checking environment finds). -/
def Machine.lawfulName (decl : Name) (input : Bool) : Name :=
  decl.str (if input then "machineLawfulInput" else "machineLawfulState")

namespace MachineAttr
open Lean Elab Meta Term

def mkEntry (decl : Name) : TermElabM (Expr × Array (Name × Expr × Expr)) := do
  let info ← getConstInfo decl
  let doc := ((← findDocString? (← getEnv) decl).getD "").trimAscii.toString
  let body ← forallTelescopeReducing info.type fun xs body => do
    unless xs.isEmpty && body.isAppOf ``Machine do
      throwError "@[leanto_machine]: {decl} must be a Leanto.Machine σ ι; its type is {info.type}"
    return body
  let σ := body.getArg! 0
  let ι := body.getArg! 1
  for (cls, what, ty) in [(``BEq, "BEq", σ), (``Hashable, "Hashable", σ),
      (``EncodeJson, "Leanto.EncodeJson", σ), (``EncodeJson, "Leanto.EncodeJson", ι)] do
    let ok ← try pure (← synthInstance? (← mkAppM cls #[ty])).isSome catch _ => pure false
    unless ok do
      throwError "@[leanto_machine]: {decl}: the type {ty} needs a {what} instance \
        (states: `deriving DecidableEq, Hashable, Leanto.EncodeJson`; inputs: `deriving Leanto.EncodeJson`)"
  for (cls, ty) in [(``LawfulBEq, σ), (``LawfulBEq, ι)] do
    let ok ← try pure (← synthInstance? (← mkAppOptM cls #[some ty, none])).isSome catch _ => pure false
    unless ok do
      throwError "@[leanto_machine]: {decl}: the type {ty} needs a LawfulBEq instance for its BEq \
        (`deriving DecidableEq` gives one; so does `deriving instance LawfulBEq for ...`). \
        The checker's soundness theorems assume it: a BEq that tells states apart wrongly \
        can hide a failing state"
  -- the evidence for the BEq instances the entry captures (the ones its `check`
  -- elaborates below, in this same scope): LawfulBEq of that very instance
  let mut lawful : Array (Name × Expr × Expr) := #[]
  for (input, ty) in [(false, σ), (true, ι)] do
    let b? ← try synthInstance? (← mkAppM ``BEq #[ty]) catch _ => pure none
    if let some b := b? then
      let l? ← try synthInstance? (← mkAppOptM ``LawfulBEq #[some ty, some b]) catch _ => pure none
      if let some l := l? then
        lawful := lawful.push (Machine.lawfulName decl input, ← instantiateMVars (← inferType l), ← instantiateMVars l)
  let stx ← `(({ decl := $(quote decl.toString), description := $(quote doc),
                 run := fun proofChecked => Leanto.Machine.check $(mkCIdent decl) $(quote decl.toString) proofChecked,
                 symmetryProof := Leanto.Machine.provedSymmetry $(mkCIdent decl) } : Leanto.MachineEntry))
  let e ← elabTermEnsuringType stx (Lean.mkConst ``MachineEntry)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar then throwError "@[leanto_machine]: could not elaborate the entry for {decl}"
  if lawful.any fun (_, t, v) => t.hasMVar || v.hasMVar then
    throwError "@[leanto_machine]: could not elaborate the LawfulBEq evidence for {decl}"
  return (e, lawful)

def addEntry (decl : Name) : AttrM Unit := do
  if (← getEnv).contains (Machine.entryName decl) then return
  let (value, lawful) ← (mkEntry decl).run' |>.run'
  for (n, type, v) in lawful do
    addDecl <| .defnDecl { name := n, levelParams := [], type, value := v,
                           hints := .opaque, safety := .safe }
  addAndCompile <| .defnDecl { name := Machine.entryName decl, levelParams := [],
                               type := Lean.mkConst ``MachineEntry, value,
                               hints := .opaque, safety := .safe }

end MachineAttr

/-- The tier named by a `@[leanto_machine (tier := …)]` syntax, scanned
from its tokens: `routine` (the default) or `extended`. Any other tier
word yields a `?`-prefixed marker the registration refuses. -/
partial def machineAttrTokens : Lean.Syntax → List String
  | Lean.Syntax.node _ _ args => args.toList.flatMap machineAttrTokens
  | Lean.Syntax.atom _ t => [t]
  | Lean.Syntax.ident _ _ n _ => [n.toString]
  | Lean.Syntax.missing => []

def machineTierOf (stx : Lean.Syntax) : String := Id.run do
  let toks := machineAttrTokens stx
  match toks with
  | _ => Id.run do
    let rec go : List String → Option String
      | "tier" :: ":=" :: v :: _ => some v
      | _ :: rest => go rest
      | [] => none
    match go toks with
    | none => "routine"
    | some "extended" => "extended"
    | some "routine" => "routine"
    | some v => "?" ++ v

/-- Tag a `Leanto.Machine` for `leanto check <Module>`: the compiled
search, both certificates re-checked, exit 1 with the shortest trace on
failure, exit 3 when a liveness lasso lies wholly at the bound.
`@[leanto_machine (tier := extended)]` marks the machine extended
(routine is the default); `leanto machines check` runs routine tiers
by default and extended with `--tier extended`. -/
syntax (name := leanto_machine) "leanto_machine"
  (ppSpace "(" ppSpace ident ppSpace ":=" ppSpace ident ")")? : attr

initialize machineAttr : Lean.ParametricAttribute String ←
  Lean.registerParametricAttribute {
    name := `leanto_machine
    descr := "check this Leanto.Machine with `leanto check` (bounded model: its `inputs` list); `(tier := extended)` for the extended tier"
    applicationTime := .afterCompilation
    getParam := fun n stx => do
      let tier := machineTierOf stx
      if tier.startsWith "?" then
        throwError "@[leanto_machine]: {n}: unknown tier in `{stx}` (want `routine` or `extended`)"
      MachineAttr.addEntry n
      return tier }

/-- Every declaration tagged `@[leanto_machine]` in `env`, sorted. -/
def machineDecls (env : Lean.Environment) : Array Lean.Name := Id.run do
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    if (machineAttr.getParam? env n).isSome then acc.push n else acc
  names.qsort Lean.Name.lt

end Leanto
