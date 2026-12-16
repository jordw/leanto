import Leanto

/-! Proved end to end only *under the transcription hypothesis*
(`TranscriptionFaithful`, docs/end-to-end.md): every link holds except that
`f_ir` is not shown to be its plain IR's denotation (Leanto/Denote.lean),
because each function here is outside the denotation for a reason that is
part of its design, not a construct not yet added:

* `pick` has a type parameter. The denotation's types are closed (`STy` has
  no variables), so it gives no meaning to a function of every type `α`.
* `twiceLocal` binds a function to a local. The denotation encodes each Lean
  value as the IR value it is (`enc`), and an IR closure carries IR code, which
  a Lean function does not have: a function-typed value has no encoding
  (a lambda passed straight to `List.map` and the like is denoted inline,
  `Denote.denHO`, so it needs none). TypeScript's checker does not cover a
  function value either, so there it stops at link 3.

`tests/validate/hypothesis.sh` checks the label and the `--require-proved`
refusal in the languages with a backend proof (TypeScript, Rust, Go, Java). -/

namespace Fixtures.ValidateHyp

/-- A type parameter: outside the denotation's closed types. -/
@[leanto] def pick {α : Type} (b : Bool) (x y : α) : α := if b then x else y

/-- A function bound to a local: a function-typed value has no encoding. -/
@[leanto] def twiceLocal (x : Nat) : Nat :=
  let f := fun y => y + 3
  f (f x)

end Fixtures.ValidateHyp
