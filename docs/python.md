[← README](../README.md)

# Using leanto from Python

The generated code is typed Python 3.12 over plain values. You import it and
call it in your app's process. It needs no package: leanto writes its
runtime, `rt.py`, with the code. Every `@[leanto]` function is proved to
return what the Lean returns before anything is written
([guide](guide.md#generate-leanto-gen)).

## Generate it

```sh
leanto gen MyApp.Domain --to py --out src/gen
```

Python has no options of its own. `--no-codecs` leaves out the JSON
encoders and decoders; `--proofs <Modules...>`, `--require-spec[=one|any|all]`,
`--check` and `--explored <records...>` put each function's contract in its
doc comment, as in every language ([proofs.md](proofs.md)). `--to` and
`--out` can repeat to generate several languages in one run.

Files written, for `MyApp.Domain` (module and package names are snake case,
`MyApp` is `my_app`):

```
src/gen/__init__.py
src/gen/rt.py                the runtime
src/gen/py.typed
src/gen/my_app/__init__.py
src/gen/my_app/domain.py     the module: types, functions, JSON codecs
src/gen/.leanto-files        what leanto wrote, so a rerun removes stale files
```

The `--out` directory is itself a package: import `gen.my_app.domain` with
`src/` on the path, or generate into the directory whose name you want
(`--out src/logic` gives `logic.my_app.domain`). Generated modules import
the runtime relatively (`from .. import rt`). Leanto never overwrites a file
it did not write: it stops and lists them. Do not edit generated files;
change the Lean and regenerate.

## How Lean types appear

| Lean | Python |
|---|---|
| `Nat`, `Int`, `UInt8`..`UInt64`, `Char` (its code point) | `int` |
| `String`, `Bool` | `str`, `bool` |
| structure | frozen-style dataclass with slots (`@rt.record`); fields in order |
| enum-like inductive | `Literal["basic", "silver", "gold"]` (a `type` alias) |
| other inductive | one class per constructor, named `<Type><Ctor>` (`PhaseIdle`, `MsgPrepare`), and `type Phase = PhaseIdle \| …`; match with `match`/`case` |
| `Option α` | `α \| None`; `rt.Some[α] \| None` when `α` can itself be `None` |
| `α × β` | `tuple[A, B]` |
| `List α` | `rt.List[A]`, a linked list: `None` or the tuple `(head, tail)` |
| `Array α` | `tuple[A, ...]` |
| `Leanto.Map`, `Leanto.Set` | `rt.Map[K, V]` (`None` or an `rt.Node`), `rt.Set[A]`: balanced trees |

`Nat` and `Int` are Python ints, so `3 - 5 = 0` and big values behave as in
Lean (division by zero is 0, `%` by zero is the dividend). `UIntN` wrap as
in Lean. A type parameter is a type variable (`Except[E, A]`); `Except` is
an ordinary generated union, `ExceptOk` and `ExceptError`, each with a field
`a`. Values are never modified by the functions.

A list is a nested tuple, not a Python list: build one by hand
`(1, (2, None))` or convert at the boundary. A map is a tree you read through
the Lean functions that use it; two equal maps can be different trees.

## Calling it

Public functions are `snake_case` and are in `__all__`: `tier_pct`,
`date_of_days` (Lean `Date.ofDays`). Helpers start with `_`. A constant is a
function of no arguments: `catalog()`.

```python
from gen import shop

items = (shop.LineItem("a", 250, 3), None)    # a one-element list
shop.subtotal(items)                           # 750
```

What other code passes in is not trusted: a public function checks its
arguments, and a structure checks its fields when it is made, and raises
`ValueError` (a wrong `int` or `str`) or `TypeError` (anything else)
naming the place, for example `refused("LineItem.qty", "an int, not
negative", -3)`. So `shop.LineItem("a", 250, -3)` raises instead of
computing something Lean cannot. A real host is
[apps/refund/host/py/refunds.py](../apps/refund/host/py/refunds.py), which
matches on the generated request classes.

## JSON

Unless `--no-codecs`, the module also has `encode_t(a) -> str` and
`decode_t(text) -> Except[str, T]` for each type that its function
signatures use, as Lean's own `Leanto.EncodeJson` writes it. `Nat`, `Int` and
`UIntN` are decimal strings, a `Char` is a one-character string, a
structure is an object, a union an object with `"tag"`, an `Option` is
`null` or the value, a pair is an array, a map is an array of `[key, value]`
in key order. A decode error says where in the text it is and why. A
workflow also gets `workflow_start`, `workflow_next` and `workflow_trace`
([workflows.md](workflows.md)).

## Checks the project runs

`Small/py/check.sh` generates the code and runs `mypy --strict` and
`pyright` (strict, with the extra rules in
[Small/config/pyrightconfig.json](../Small/config/pyrightconfig.json)) on
it, then runs it against Lean's own answers for the runtime's operations
and for sample programs. The billing and refund apps run their conformance
tests (pytest, with pyright strict) on the generated Python.
