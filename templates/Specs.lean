import {{name}}

/-!
# What {{name}} promises

Each `def` of type `Prop` in a `Spec` namespace is an approved promise
about the code, stated so that a reviewer can read it without reading
the proof. Its proof is the theorem of that type in `Proofs/`;
`{{check}}` fails if a promise has no proof, or a proof uses `sorry`.

This directory is human-owned: approved requirements live here, and a
spec here appears in generated code's contract comments. To propose a
new or changed promise, draft and prove it under `proposals/` first
and ask for approval (see `proposals/README.md`); it joins this file
only when a person adopts it.
-/

namespace {{name}}.Spec

/-- A discount never raises the price. -/
def discountNeverRaises : Prop :=
  ∀ cents percent, discounted cents percent ≤ cents

/-- Splitting an order in two does not change what it costs. -/
def subtotalOfAppend : Prop :=
  ∀ a b, subtotal (a ++ b) = subtotal a + subtotal b

end {{name}}.Spec
