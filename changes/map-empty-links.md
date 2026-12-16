---
section: Added
---
- Proved end to end: `map_empty` (an empty `HashMap`) is linked to its runtime
  spelling in Go (`rt.EmptyMap()`), Java (`Map.of()`), Rust (`Map::new()`) and
  Python (`{}`), so functions that start from an empty map are no longer
  stopped at the runtime link.
