---
section: Breaking
---
- Python: a dataclass field named `str`, `int`, `bool`, `tuple`, `list`,
  `object`, `rt` or `unchecked` is now `str_` (and so on); its JSON key is
  unchanged. Migration: rename the keyword and attribute (`Named(str_=…)`,
  `n.str_`).
- Python: invalid host values raise `rt.InvalidValueError` where they
  enter (they used to be computed with, or raised `TypeError` deep in a
  `match`). Migration: pass valid values; `except TypeError` and
  `except ValueError` still catch it.
- Python: a `List`/`Array` argument or field must be a `tuple` (a `list`
  was accepted, and compared unequal to Lean's results). Migration:
  `tuple(xs)`.
- Python: the recursion limit is no longer raised for the whole process on
  import. Migration: host code that relied on it raises it itself.
- Python: `rt.map_in` and `rt.freeze_map_field` are gone, and encoding a
  `str` with a lone surrogate raises `rt.InvalidValueError` (still a
  `ValueError`). Migration: none for host code that uses the generated API.
