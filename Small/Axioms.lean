import Leanto.Small.Gen
import Leanto.Frontend.Workflow
/-! The proofs that every generated module rests on use Lean's three standard axioms and no others. -/
open Lean
run_cmd for t in [``Leanto.Verification.ToJS.toJS_ok, ``Leanto.Verification.ToJS.ts_ok, ``Leanto.Verification.ToJS.jsOK, ``Leanto.Small.Go.goOK, ``Leanto.Small.Rb.rbOK,
    ``Leanto.Small.Py.pyOK, ``Leanto.Small.Java.javaOK, ``Leanto.Small.Rust.rustOK, ``Leanto.Frontend.WorkflowRun.text_eq] do
  for a in ← Elab.Command.liftCoreM (collectAxioms t) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{t} uses {a}"
