---
section: Breaking
---
- Python: every constructor class is named `<Type><Ctor>`
  (`Effect.rejected` is `EffectRejected`, `Shape.circle` is
  `ShapeCircle`). A class was prefixed only when its bare name collided
  with another declaration in the module, so `Effect.rejected` was
  `Rejected` until an unrelated type gained a `rejected`, which renamed it
  (samples/Python F6). Only a name really taken by a type or another
  type's constructor now gets a `_` (`ShapeCircle_` next to `structure
  ShapeCircle`). Migration: rename imports, `isinstance` and `case`
  patterns from the bare name to the prefixed one (`Rejected` →
  `EffectRejected`, `Circle(r=r)` → `ShapeCircle(r=r)`); a class that was
  already prefixed keeps its name. pyright or mypy lists every place.
- A parameter Lean never named (a definition by pattern matching, `def
  step (s : State) : Event → …`) is named after its type when the type is
  not Lean's own: `step(s, event)`, was `step(s, x)`, in every language
  (samples/Python F10, also Ruby and Java's logs). Migration: in Python and
  Ruby, a call passing it by keyword (`x=`) uses the new name; error
  messages name it too.
