---
section: Changed
---
- Unrecurse: the pass's helpers and the IR helpers it uses are total
  (structural recursion, bounded fresh-name searches in place of `while`
  loops), with the same results; generated code is unchanged
  (`bin/gen-diff origin/main`, byte-identical). The fresh-name searches are
  proved to return the first free name (Correctness/Passes/Unrecurse.lean).
  The meaning of the rewritten functions is not yet proved.
