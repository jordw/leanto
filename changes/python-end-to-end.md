---
section: Added
---
- Proved end to end, Python: `leanto gen` proves each Python function from
  its Lean definition to the printed Python before writing anything, and
  refuses a form it cannot carry with its location and the reason. Inside
  generated code a `List` is a linked list (`tuple[A, List[A]] | None` in
  the runtime, Leanto/Small/py/rt.py) and an `Option` is `rt.Some(v)` or
  `None`; host code keeps tuples and `T | None`, converted at the boundary.
  The runtime primitives are linked to their proofs
  (Leanto/Small/PyOps.lean, `pyOK`).
