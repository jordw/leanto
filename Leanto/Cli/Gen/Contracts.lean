import Leanto.Cli.Gen.Files
import Leanto.Schema.Schema

/-! What the generated comments and the schema say of each function's specs (`--proofs`, `--require-spec`). -/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Backend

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
      for c in (← userTypes t #[]) do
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
          s.status == .testedOnly, false⟩]
      for s in c.specs.filter (·.position == .assumes) do
        guarantees := guarantees ++ [⟨c.fn, s.name, docs.getD s.name "", s.statusText, false, true⟩]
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

end Leanto.Cli.Gen
