---
section: Added
---
- `Std.TreeMap` and `Std.TreeSet` (ordered maps) in all six languages, with
  iteration in Lean's order: the keys' `compare`, which every host reproduces
  (unlike `Std.HashMap`'s order, docs/limitations.md). Keys are `Nat`, `Int`,
  `String`, `Char`, `Bool` or `UIntN`; `insert`, `erase`, `get?`, `m[k]?`,
  `getD`, `contains`, `size`, `isEmpty`, `toList`, `keys`, `values`, `foldl`,
  `for` loops, `ofList`, `minKey?`/`maxKey?`, `filter`, `any`, `all` (and the
  set forms). Other comparators, user `Ord` instances, pair/option/list keys
  and `get!` are rejected with a located error (docs/design.md §3.3.1,
  Fixtures/OrderedMap.lean).
