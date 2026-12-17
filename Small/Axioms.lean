import Leanto.Small.Gen
import Leanto.Small.Workflow
/-! The proofs that every generated module rests on use Lean's three standard axioms and no others. -/
open Lean
run_cmd for t in [``Leanto.Small.ToJS.toJS_ok, ``Leanto.Small.ToJS.ts_ok, ``Leanto.Small.ToJS.jsOK, ``Leanto.Small.Go.goOK, ``Leanto.Small.Rb.rbOK,
    ``Leanto.Small.Py.pyOK, ``Leanto.Small.Java.javaOK, ``Leanto.Small.Rust.rustOK, ``Leanto.Small.WorkflowRun.text_eq] do
  for a in ← Elab.Command.liftCoreM (collectAxioms t) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{t} uses {a}"
