import Leanto.Small.Gen
import Leanto.Frontend.Workflow
/-! The proofs that every generated module rests on use Lean's three standard axioms and no others. -/
open Lean
run_cmd for t in [``Leanto.Verification.ToJS.toJS_ok, ``Leanto.Verification.ToJS.ts_ok, ``Leanto.Verification.ToJS.jsOK, ``Leanto.Backend.Go.goOK, ``Leanto.Backend.Ruby.rbOK,
    ``Leanto.Backend.Python.pyOK, ``Leanto.Backend.Java.javaOK, ``Leanto.Backend.Rust.rustOK, ``Leanto.Frontend.WorkflowRun.text_eq] do
  for a in ← Elab.Command.liftCoreM (collectAxioms t) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{t} uses {a}"
