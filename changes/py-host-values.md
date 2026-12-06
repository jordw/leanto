---
section: Fixed
---
- Python: values host code builds are checked where they enter: a
  dataclass it constructs (`__post_init__`) and the arguments of a
  `@[leanto]` function, nested values included (tuple elements, options,
  pairs, map keys and values, the fields a generic type's arguments fix).
  A negative or `bool` `Nat`, an out-of-range `UInt`/`Fin`, an unknown enum
  tag or union class, a `str` with a lone surrogate, a broken invariant:
  each is `rt.InvalidValueError` (a `ValueError` and a `TypeError`) naming
  the path (`Order.items[1].qty`), never a wrong answer. A host `dict` is
  copied into a `PMap` at any depth, under type parameters too (it was
  copied only as a field or an argument). Fixtures/HostValues.lean;
  docs/guide.md, "Python: values the host makes".
- Python: importing generated code no longer raises the process's recursion
  limit; codecs and functions that can recurse raise it while they run and
  restore it when the last such call returns, in any thread. Recursion
  through a lambda or `List.map` no longer stops at C's recursion limit
  (callbacks are called from Python on those paths): 20,000 levels are
  tested, about 200,000 run.
- Python: the generated code and runtime pass `mypy --strict` (an `Option`
  of a union failed), checked by bin/test's py lane (mypy 2.4.1 in the dev
  image).
- Python: helper names no longer spell out compiler internals
  (`_private_init_data_list_impl_0_list_erase_tr_go` is `_list_erase_tr_go`;
  a specialisation made inside Lean's library is named after the function).
