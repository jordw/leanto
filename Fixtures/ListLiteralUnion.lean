import Leanto

/-! An unannotated `let` bound to a list literal that holds a structure
update whose field is a non-enum union (docs/findings.md, "A fresh TypeScript user's friction", 2026-12-06; the
TypeScript sample's FRICTION.md #1). TypeScript once emitted an
unannotated `const ys = [{ id: x, st: { tag: "a" } }, ...]`, widened `tag`
to `string` and failed `tsc --strict` (TS2322). Generating it in every
language and type-checking the result is the test. -/

namespace Fixtures.ListLiteralUnion

@[leanto] inductive St where
  | a
  | b (r : String)

@[leanto] structure Item where
  id : Nat
  st : St

@[leanto] def mark (x : Item) (xs : List Item) : List Item :=
  let ys := { x with st := .a } :: xs.filter (·.id != x.id)
  ys

/-- The same through an `Option`, a pair and an `Array`. -/
@[leanto] def markAll (x : Item) (xs : Array Item) : Option Item × Array Item :=
  let o := some { x with st := .b "held" }
  let p := (o, #[{ x with st := .a }] ++ xs)
  p

end Fixtures.ListLiteralUnion
