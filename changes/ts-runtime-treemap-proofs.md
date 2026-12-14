---
section: Added
---
- Correctness: the TypeScript ordered map's insert, find and erase (`treeInsert`,
  `treeFind`, `treeErase` and their balancing) are proved equal to `Std.TreeMap`'s
  `insert`, `get?` and `erase` on the in-order sequence, over stated host clauses
  for bigint order and identity (Correctness/Runtime/TSTreeMap.lean).
