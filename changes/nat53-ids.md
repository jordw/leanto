---
section: Added
---
- `Leanto.Nat53` and `Int53` have `Hashable`, `Repr`, `ToString` and `Ord`
  instances and can be the keys of a `Std.HashMap`/`HashSet` in every
  language, so they work for ids (Fixtures/Nat53Keys.lean). The guide
  ("Numbers: `Nat`, or `Nat53` for ids, counts and times"), README and
  `leanto init`'s notes recommend them for ids, counts and timestamps; the
  default representation of `Nat` is unchanged.
- TypeScript: passing a `number` where a `Nat`/`Int` is expected, or a
  `bigint` where a `Nat53`/`Int53` is, throws a message that says how to
  convert it (`rt.nat(5)`, `rt.toNumber(5n)`) or to declare the type
  `Nat53`.
