---
section: Added
---
- Correctness/Runtime/Python.lean and Correctness/Runtime/Ruby.lean prove that the inline `uint*` and `sint*` operators the Python and Ruby backends print (the `uintPrim` and `sintPrim` arms, quoted from the backend), including the shifts, equal Lean's operations at widths 8, 16, 32 and 64, over the stated host model. The sign wrap and the shift facts are shared in Correctness/Runtime/FixedWidth.lean. Not covered: the `to_sint<t>` wrap, `of_bool`, and the operand precedence the printer inserts.
