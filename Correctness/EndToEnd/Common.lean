import Leanto.IR.Eval

/-!
# End to end: what every language's statement shares (proofs-0.8, the chain)

The chain (docs/correctness.md, "End to end") is stated against the total IR
evaluator, `Leanto.IR.Eval.evalCall`, run on the *plain* IR program `p` (the one
`gen --validate` transcribes: `leanto dump-ir --plain`).

**A Lean function, as the statement sees it** (`LeanFn`): its arguments as one
type `α`, its result type `β`, the Lean function `fn`, the transcription `fnIr`
leanto printed from its plain IR (Leanto/Transcribe.lean), and how a Lean value
is an IR value (`encA`, `encB`: the value correspondence the conformance
vectors use, e.g. a `Nat` is `.nat n`).

**Link 1** is two facts:
* `fn = fnIr`: proved per function, at generation time, by `gen --validate`
  (Leanto/Validate.lean; its tactics, Correctness/Validate/ for the hint
  lemmas). The theorems below take it as a premise; `gen` labels a function
  proved end to end only when that proof elaborated with the standard axioms.
* `TranscriptionFaithful`: **a hypothesis, not proved.** It says the printed
  transcription computes what the evaluator computes on the plain IR: whenever
  `evalCall p f` returns a value on the encoded arguments, that value encodes
  what `fnIr` returns. Nothing proves the printer right; this is the one place
  the chain trusts it, and it is as narrow as the chain needs: one program (the
  plain IR), one function, and only the runs that return.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval
open Lean (Name)

/-- A Lean function, its transcription, and how their values are IR values. -/
structure LeanFn where
  /-- the arguments, as one type (a tuple of the parameters) -/
  α : Type
  /-- the result -/
  β : Type
  /-- the arguments as the IR values a call passes -/
  encA : α → List Val
  /-- a result as an IR value -/
  encB : β → Val
  /-- the Lean function -/
  fn : α → β
  /-- its transcription `f_ir`, printed from the plain IR -/
  fnIr : α → β

/-- **The transcription hypothesis** (link 1, not proved; docs/correctness.md):
on the plain IR program `p`, whenever the evaluator's call of `f` on encoded
arguments returns a value, it is the encoding of what the transcription returns. -/
def TranscriptionFaithful (p : Program) (f : Name) (F : LeanFn) : Prop :=
  ∀ (a : F.α) (fuel : Nat) (v : Val), evalCall p f (F.encA a) fuel = .ok v → v = F.encB (F.fnIr a)

/-- Link 1, both facts: a value the plain IR returns is the Lean function's. -/
theorem lean_value {p : Program} {f : Name} {F : LeanFn} (hval : F.fn = F.fnIr)
    (hT : TranscriptionFaithful p f F) {a : F.α} {fuel : Nat} {v : Val}
    (h : evalCall p f (F.encA a) fuel = .ok v) : v = F.encB (F.fn a) := by
  rw [hval]
  exact hT a fuel v h

end Correctness.EndToEnd
