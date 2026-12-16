---
section: Added
---
- Proved end to end, Python: inside generated code a `List` is a chain of
  immutable cons cells, an `Array` a tuple and an `Option` `rt.Some(v)` or
  `None` (host code keeps tuples and `T | None`, converted at the boundary,
  the conversions proved inverse); every body is built as a tree
  (`Leanto/Backend/PyAst.lean`) that `chkFn` (`PyCheck.lean`) checks against
  the IR, and `py_end_to_end` (Correctness/EndToEnd/Python.lean) chains the
  links for each function `pyE2eOk` accepts, with 41 primitives linked.
  `gen --to py --validate` labels such a function `leanto: proved end to
  end (Python)`, and `--require-proved` accepts it.
