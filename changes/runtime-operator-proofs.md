---
section: Added
---
- Model-based proofs that the inline `uint*` and `sint*` operators the Python
  and Ruby printers emit, including the shifts, equal Lean's operations at
  widths 8, 16, 32 and 64, over the stated host model. Not covered: the
  `to_sint<t>` wrap, `of_bool`, and the operand precedence the printer inserts.
