---
section: Changed
---
- A local or parameter with a subscript keeps its digit in generated code:
  `s₁ e₁ s₂ e₂` are `s1, e1, s2, e2`, not `s_, e_, s_2, e_2`
  (Fixtures/Batch14.lean).
