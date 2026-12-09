---
section: Changed
---
- Errors: `for` over a `Std.HashMap` or `Std.HashSet`, and the `toList`,
  `keys` and fold refusals on a hash map or set whose order leanto does not
  reproduce, now name the fix: `Std.TreeMap` or `Std.TreeSet`, which iterate
  in key order in every language (for keys `Nat`, `Int`, `String`, `Char`,
  `Bool` or `UIntN`; other keys keep a list next to the map). The message
  still gives the location and reason (Fixtures/RefusalHints.lean).
