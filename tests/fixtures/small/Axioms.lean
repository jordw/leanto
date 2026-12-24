import Leanto.Cli.Gen
/-! The proofs that every generated module rests on use Lean's three standard axioms and no others. -/
open Lean
run_cmd for t in [``Leanto.Verification.ToJS.toJS_ok, ``Leanto.Verification.ToJS.ts_ok, ``Leanto.Verification.ToJS.jsOK, ``Leanto.Backend.Go.goOK, ``Leanto.Backend.Ruby.rbOK,
    ``Leanto.Backend.Python.pyOK, ``Leanto.Backend.Java.javaOK, ``Leanto.Backend.Rust.rustOK,
    -- those about a file's text, and about the runtime as its file has it
    ``Leanto.Backend.TypeScript.text_ok, ``Leanto.Backend.TypeScript.wrapped_ok,
    ``Leanto.Backend.Go.Tree.text_ok, ``Leanto.Backend.Go.Tree.wrapped_ok, ``Leanto.Backend.Go.Real.real_ok,
    ``Leanto.Backend.Ruby.Tree.text_ok, ``Leanto.Backend.Ruby.Tree.wrapped_ok, ``Leanto.Backend.Ruby.Real.real_ok,
    ``Leanto.Backend.Python.Tree.text_ok, ``Leanto.Backend.Python.Tree.wrapped_ok, ``Leanto.Backend.Python.Real.real_ok,
    ``Leanto.Backend.Java.Tree.text_ok, ``Leanto.Backend.Java.Tree.wrapped_ok, ``Leanto.Backend.Java.Real.real_ok,
    ``Leanto.Backend.Rust.Tree.text_ok, ``Leanto.Backend.Rust.Tree.wrapped_ok, ``Leanto.Backend.Rust.Real.real_ok] do
  for a in ← Elab.Command.liftCoreM (collectAxioms t) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{t} uses {a}"
