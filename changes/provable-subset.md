---
section: Breaking
---
- Removed: the separate provable-subset listing and every tested-only label.
  `leanto gen` either proves a function, in every language it is generated
  to, or refuses it with its location, the construct it cannot carry and what
  to write instead (docs/provable-subset.md and docs/limitations.md). Nothing
  is generated unproved, so there is no subset to list ahead of a run: run
  `gen` (or `leanto list <Module>` for the `@[leanto]` declarations) and the
  refusal names the first unsupported construct.
