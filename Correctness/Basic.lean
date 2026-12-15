/-!
# Correctness: proofs about leanto itself

Not about users' business rules (those are `Specs/` and `Proofs/`): these are
proofs that leanto's own pieces mean what they claim. Each area has its own
directory, and `docs/correctness.md` states what is proved, what is modelled,
and what stays trusted.

* `Correctness/Eval/`: the Core IR evaluator, total by fuel (proposals/proofs-0.8.md, M1)
* `Correctness/Passes/`: Simplify and the self tail call loop (TailLoop) preserve meaning (M3)
* `Correctness/Validate/`: pre-pass IR equals the Lean source, per function (M2)
* `Correctness/Runtime/<Lang>.lean`: each runtime's arithmetic core, proved
  against Lean over an explicit model of the host's operations (M4)

Rules, checked by tests/correctness/run.sh in the build lane:
* no `sorry`, `admit`, `axiom` or `native_decide` anywhere under Correctness/;
  a host-language assumption is a *definition* named in a `-- model:` comment,
  never an axiom;
* a runtime function a proof is about is quoted verbatim from its source file
  in a `/- source: <path>` ... `-/` block, and the check fails when the runtime
  no longer contains that text: a model cannot drift from the code silently.
-/
