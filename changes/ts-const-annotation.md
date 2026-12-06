---
section: Fixed
---
- TypeScript: a `let` bound to a list, option, pair or array literal that
  holds a structure update with a union field (`let ys := { x with st := .a }
  :: xs`) came out as an unannotated `const`, whose `tag` TypeScript widened
  to `string`, failing `tsc --strict` (TS2322). Such a `const` is now
  annotated with its type (Fixtures/ListLiteralUnion.lean).
