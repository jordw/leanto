---
section: Fixed
---
- Inductive types with no constructors (`Empty`, `PEmpty`, or a user
  `inductive Never : Type where`) generated invalid code in every language
  (`export type Never = ;` in TypeScript, `Literal[]` in Python). They are
  now refused with a located error at the `@[leanto]` line that reaches
  them, which names the type and says to use `Unit` or a type with a
  constructor (Fixtures/UnsupportedEmpty.lean).
