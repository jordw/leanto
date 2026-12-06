---
section: Added
---
- Python: docs/python.md, the Python counterpart of typescript.md and
  go.md: types at the boundary, constructor classes, tuples, maps, codecs
  (`encode`, `decode`, `encode_value`, `decode_value`, `rt.DecodeError`)
  and the JSON format, what a `step` costs, mypy/pyright and ruff.
- Python: the generated package has a `ruff.toml` (ruff's default rules,
  target 3.12, `ruff format` excluded), so `ruff check .` and `ruff format
  --check .` pass from a host project's root whatever rule set it uses
  (samples/Python F8: 104 findings with a typical rule set, 2 files
  reformatted). Generated code and the runtime pass ruff's default rules
  (133 findings over the fixtures before: import order, `__all__` order,
  `a <= x and x <= b`, `not a == b`, repeated `elif` bodies, …), and the
  runtime is `ruff format`-clean; bin/test's py lane runs both checks, and
  the dev image has ruff 0.17.6.
