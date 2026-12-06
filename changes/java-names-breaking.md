---
section: Breaking
---
- Java: a function in a namespace is lowerCamelCase, as Java names a
  method: Lean `State.empty` is `Logic.stateEmpty()` (was
  `State_empty()`), `URL.parse` is `urlParse`, `Node.init` is `nodeInit`.
  A function without a namespace is unchanged (`step`). Migration: rename
  the calls (`Logic.State_empty()` → `Logic.stateEmpty()`); `javac` names
  each one.
- Java: the messages of an argument check name the argument's position
  as well as its name: `Logic.step argument #2 x is null` (was `argument
  x`), since a parameter Lean binds by pattern matching has no name of its
  own. Migration: update tests that compare these messages.
