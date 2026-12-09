# Python backend audit (2026-12-05)

Scope: `Leanto/Backend/Python.lean`, `runtime/py/leanto_rt.py`, the committed
snapshot `tests/py/gen`, and new probe programs (`audit/py/probe`). Audited
`main` at `efa0ee2`. Lean computed every expected value (`#eval IO.print report`
in each probe module; the text lands in `probe/.lake/build.log`). Nothing in
leanto's code or snapshots was changed.

## How to run

```sh
bin/dev sh audit/py/probe/run.sh          # build probes (Lean prints expected reports), gen Python into audit/py/gen
python3 audit/py/diff_report.py           # each probe's report(): Python vs Lean
python3 audit/py/diff_report.py --no-digit-limit   # same, with CPython's 4300-digit limit lifted (to see past F1)
python3 audit/py/deep_cases.py            # F2: stack depth, case by case
python3 audit/py/recursion_limit.py       # F2: what a higher recursion limit does and does not fix (~2 min)
python3 audit/py/codec_deep.py            # F6: deep JSON
python3 audit/py/codec_threads.py         # F7: _deep race
python3 audit/py/codec_edges.py           # F1/F6/F12: hostile / large JSON
python3 audit/py/host_boundary.py         # F8, F10, F12
python3 audit/py/microbench.py            # F13
cd tests/py && mypy --strict -p gen       # F5 (mypy 2.4.1)
bin/dev sh -c 'cd audit/py && pyright'    # F3, F4, F9 on the probes (pyright strict, the tests/py config)
cd tests/py && PYTHONPATH=../../audit/py python3 -m pytest -q -p leakcheck_plugin   # builder-leak check (negative)
```

`audit/py/gen` is not committed: run `audit/py/probe/run.sh` first.

## Status (2026-12-05, after the fixes)

| Finding | Status | Commit |
|---|---|---|
| F1 big Nat/Int `toString`/JSON | **fixed**: 500-digit chunks (`rt.nat_repr`, `_parse_digits`); vectors `panicStr (2^20000)` | `353c8e97` |
| F2 host-stack recursion | **fixed**: `==`/`hash`/`repr` of recursive types iterative (`rt.deep_eq`…); tree and mutual recursion a loop past 200 levels (Leanto/Machine.lean); recursion through a lambda or `List.map` calls its callbacks from Python, not C, and runs under `with rt.deep:` (limit raised while it runs, restored after; import changes nothing): `depthVia 20000`, `Rose.total (spine 20000)` (tests/py/recursion_test.py, 2026-12-06) | `2f0b2cab`, 2026-12-06 |
| F3 `from pkg import __init__` | **fixed**: `from <parent> import <pkg> as alias`; fixture `Fixtures.PyOnly.Pkg.Child.bothLabels` (TypeScript has the same clash: `tsc` rejects an import named like a local, so it is Python-only) | `c33f0914` |
| F4 type parameter shadows a class | **fixed**: renamed `A_` (`typeVarM`); fixture `Fixtures/PyOnly.lean` | `0655abda` |
| F5 mypy --strict | **fixed**: the last one (an `Option` of a union, `A \| None` solved as `object`) prints `rt.option_map_by_f`; fold initial values `None` or a union constructor are cast; mypy 2.4.1 in the dev image, `mypy --strict` over the generated code and runtime in bin/test (2026-12-06) | `5748fd07`, 2026-12-06 |
| F6 deep JSON → RecursionError | **fixed**: iterative parse/dump fallback, `DecodeError` "nested too deeply"; also decoders' paths were quadratic in depth (fixed) | `5bc936cc` |
| F7 `_deep` race | **fixed**: limit only ever raised; since 2026-12-06 raised while any codec or recursive function runs (a count of users, so one thread's return never lowers it under another) and restored after | `edd9c314`, 2026-12-06 |
| F8 host dicts | **fixed**: a host `dict` is copied into a `PMap` at any depth (tuples, pairs, options, type parameters) where it enters, and every host value is checked there (`rt.InvalidValueError`: negative or `bool` `Nat`, tags, lone surrogates, `Fin`, invariants; tests/py/host_values_test.py, 2026-12-06); decoders return `PMap` | `8443d295`, 2026-12-06 |
| F9 enum list literal | **fixed** with F15's tuple literals | `3a6c86fb` |
| F10 complete match without `case _` | **fixed**: `rt.not_a_value` raises `TypeError`; since 2026-12-06 the argument check names it first (`rt.InvalidValueError`, a `TypeError`) | `67c694f9` |
| F11 modules written to one file | **fixed**: an error naming both modules (also paths equal ignoring case); the check is now Main.lean's for every language (Go G9), `Fixtures/PyClash` and tests/errors/PyClash.txt its Python test | `df3c1735` |
| F12 lone surrogates | **fixed**: encoder raises `ValueError`; since 2026-12-06 a `str` with one is `rt.InvalidValueError` (a `ValueError`) wherever it enters, and negative/`bool` Nat fields are rejected (F8) | `85047b25`, 2026-12-06 |
| F13 PMap/codec constants | **fixed** in part: lock-free reads of the newest version (13x → 3.4x, get misses 12x → 2x), codecs 3.4x → 2.0x plain json; `dataclasses.replace` unchanged | `73992764` |
| F14 Python version | **fixed**: README/guide say 3.12+; generated `__init__.py` raises `ImportError` below 3.12 | `e24705ec` |
| F15 style | list literals **fixed** (F9); 2026-12-06: helper names **fixed** (private names by their user name, library specialisations by the function, no `spec_N`), builtin-named fields **fixed** (`str_`; tests/py/naming_test.py), comprehensions are list comprehensions, `sum([… for …])` without a tuple; `while True` loops: **open** | 2026-12-06 |

External review (Gemini) hypotheses, checked: the UTF-8 cache race is
**confirmed** and fixed (`Python runtime: the UTF-8 encoding cache…`);
`_deep` "per node" is half right (only the outermost call changed the
limit: F7); F3 "a second module object" is **wrong** (it bound the
`__init__` method-wrapper: `AttributeError`); "a local `_` colliding with
an unused parameter `_`" is **wrong** (single, nested, two-parameter and
loop shapes all matched Lean); ">4300-digit ints in the codec" is F1.

## Ranked findings

Severity key: wrong result / crash / type unsoundness / perf / ergonomics / style.
**Confirmed** = reproduced here; **suspected** = argued from code, not reproduced.

### Top 5 to fix first

1. **F1** big `Nat`/`Int` → `str` crashes (and JSON of them).
2. **F2** Host-stack recursion fails at depth ~500–1000 (mutual recursion, tree recursion, nested inductives, `==`/`hash` of deep values).
3. **F3** A module that is also a package is imported as `from pkg import __init__` → crash.
4. **F4** A type parameter shadows a class of the same name (`A`) → crash.
5. **F5/F6** Codec errors escape as `ValueError`/`RecursionError` instead of `DecodeError` on hostile input (with F7, the `_deep` race).

---

### F1. `toString`/`repr`/JSON of a Nat or Int with more than 4300 digits raises — crash (confirmed)

- Lean: `Probe/Nums.lean` `bigRepr 20000 = toString (2^20000)` (6021 digits) works;
  `#eval` prints `bigReprLen 20000 = 6021`.
- Python (`audit/py/gen/probe/nums.py`): `return str(2 ** k)` →
  `ValueError: Exceeds the limit (4300 digits) for integer string conversion`.
  `diff_report.py Nums` → `CRASH`; with `--no-digit-limit` all 64 lines match Lean.
- JSON: `rt.nat_codec.encode(10**5000)` and `decode('"9…9"')` (5000 digits, valid per
  design.md §3.5) raise a plain `ValueError`, not `DecodeError` (`codec_edges.py`).
  `uint_codec(64).decode` of 5000 digits also gets the conversion error instead of
  "out of range".
- Cause: `Python.lean:625` (`nat_repr`/`int_repr` → `str(n)`), `leanto_rt.py:929/933`
  (`int(j)`, `str(v)`). CPython ≥ 3.11 (and 3.10.7+) limits int↔str to 4300 digits
  by default (`sys.int_info.default_max_str_digits`).
- Fix: an `rt.nat_repr(n)` that formats without the limit (e.g. temporarily
  `sys.set_int_max_str_digits(0)` is process-global and racy; better: split the
  number by powers of 10^k with `divmod` and format the chunks, which is also
  subquadratic), and the same in `_enc_big`/`_decode_big` (parse in chunks); in
  `_decode_big` check the UInt bound by length first. Decide whether an
  attacker-sized Nat (millions of digits) should be a `DecodeError` with a
  documented cap.

### F2. Recursion on the host stack fails near 1000 frames, sometimes ~500 — crash (confirmed)

`python3 audit/py/deep_cases.py` (Lean values in `probe/.lake/build.log`, `== Deep`):

| Probe (`Probe/Deep.lean`) | Lean | Python |
|---|---|---|
| `isEven 999` (mutual recursion, tail calls) | `false` | `RecursionError` |
| `Rose.total` of a spine 500 deep (nested inductive, `attach.map`) | `125250` | `RecursionError` |
| `depthVia 500` (recursion inside a lambda) | `500` | `RecursionError` |
| `Tree.size`/`height` of a 1200-deep BST (sorted inserts) | `1200` | `RecursionError` |
| `t == t'`, `hash(t)` of that tree (dataclass `__eq__`/`__hash__`) | (derived `BEq` is fine) | `RecursionError` |
| `repr(t)` at 900 | — | `RecursionError` |
| codec round trip of a 1200-deep `Tree` | — | `RecursionError` (the `==`) |

A degenerate BST from sorted keys is an ordinary input. README promises
"Recursion runs 20,000 levels deep"; limitations.md says tree and mutual
recursion use the host stack but gives no number, and Python's is ~20x
smaller than JS's. The codec deliberately decodes values 100,000 deep
(`_deep`), then every generated function on them crashes.
`recursion_limit.py` (3.12): with `sys.setrecursionlimit(10**6)` height and
`isEven` at 5000 work (frames are on the heap since 3.11), but dataclass
`==`/`hash` and `rose_total` (a generator inside `tuple(...)`,
`deep.py:287`) still fail: they recurse through C, which has its own limit.
- Responsible: no stack handling in `fnDecl` (`Python.lean:~890`); dataclass
  `eq=True` default in `dataclass` (`Python.lean:~868`); comprehension printing
  (`elemLambda`, `Python.lean:357`) for recursive calls.
- Fix (in order of value): (a) make mutual tail recursion a loop (one merged
  function with a state tag / trampoline) in Unrecurse, all languages benefit;
  (b) exported entry points raise the recursion limit like `_deep` (thread-safe,
  see F7); (c) don't print a recursive call inside a generator expression (use
  a list comprehension or a loop: no C frame per level); (d) for recursive
  types, `@dataclass(eq=False)` plus generated iterative `__eq__`/`__hash__`
  (the derived `BEq` is already a loop: `_inst_b_eq_chain_beq`).

### F3. A package module imported under an alias is imported as `__init__` — crash (confirmed)

- `Probe.Pkg` has a submodule `Probe.Pkg.Sub`, so it is `probe/pkg/__init__.py`.
  `Probe.User` defines its own `Item`/`helper` and uses Pkg's, so the printer
  imports Pkg under an alias: `from ..probe.pkg import __init__ as probe_pkg`
  (`gen/probe/user.py:8`). That binds the module object's `__init__` *method*;
  `probe_pkg.helper(p)` → `AttributeError: 'method-wrapper' object has no attribute 'helper'`.
  pyright: `"__init__" is unknown import symbol`; mypy: "Source file found twice".
- Responsible: `Python.lean:1106`.
- Fix: `from .. import pkg as probe_pkg` (import the package itself:
  `from {parent} import {last}`), or `import gen.probe.pkg as probe_pkg`-style relative
  `from . import`. Never import `__init__`.

### F4. A generic function's type parameter shadows a class of the same name — crash (confirmed)

- `structure A` and `def pairWithA {α} (y : α) (n : Nat) : α × A := (y, ⟨n⟩)`
  print as `def pair_with_a[A](y: A, n: int) -> tuple[A, A]: return (y, A(x=n))`
  (`gen/probe/names.py:52`). `A(x=n)` calls the TypeVar:
  `TypeError: 'typing.TypeVar' object is not callable`; the annotation is also
  wrong (`tuple[A, A]`). Lean: `pairWithA = 3`. pyright reports it.
- Same for any one-letter class (`A`, `B`, `T`) and Lean code with named type
  params (`{T : Type}` and `structure T`).
- Responsible: `typeVar` (`Python.lean:88`) ignores `Ctx.globals`; also class-level
  `typeParams` in `dataclass`.
- Fix: rename type parameters that clash with a module-level name (`A_`), as
  `localId` does for locals.

### F5. Generated code fails `mypy --strict` — type checking / ergonomics (confirmed)

`cd tests/py && mypy --strict -p gen` (mypy 2.4.1): 15 errors in 5 files of the
committed snapshot, e.g.

```
gen/fixtures/updates.py:70: Argument 1 to "reduce" has incompatible type "Callable[[tuple[()], int], tuple[int, ...]]"; expected "Callable[[tuple[()], int], tuple[()]]"
gen/fixtures/updates.py:159: Argument 1 to "strbuf_add" has incompatible type "Iterable[str]"; expected "list[str]"
gen/fixtures/aliasing.py:322: Need type annotation for "m7"
gen/fixtures/regress/__init__.py:410: Returning Any from function declared to return "int"
gen/fixtures/cases.py:156: Argument 1 to "option_map" has incompatible type ...
```

Causes: `functools.reduce(f, xs, ())` with an untyped `()` initial value
(`foldInit`, `Python.lean:~300`, only casts builder inits), builder lists typed
`Iterable[str]` by `reduce`, and an unannotated `{}`. README says the output
"passes each language's strictest checker" — true for pyright only; many
Python shops gate on mypy. Fix: cast every fold's initial value to the
accumulator type (as done for `rt.own(())`), annotate `{}`; add mypy --strict to
bin/test.

### F6. Hostile deep JSON raises `RecursionError`, not `DecodeError` — crash at the boundary (confirmed)

`codec_deep.py`/`codec_edges.py`: `"[" * 10000 + "]" * 10000` as `List Nat` →
`RecursionError` escapes `Codec.decode` (from `json.loads`'s C recursion);
a valid 20,000-deep `Chain` cannot be decoded either. A service doing
`except rt.DecodeError` returns 500 on a 20 KB request. Responsible:
`parse_json` (`leanto_rt.py:~776`) catches only `ValueError`. Fix: catch
`RecursionError` in `parse_json` and in `Codec.decode/_value` → `DecodeError(path,
"nested too deeply")`; document the depth limit. Same for F1's `ValueError`.

### F7. `rt._deep` changes the process-wide recursion limit — race between threads (confirmed)

`codec_threads.py`: decoding a 3000-deep value while another thread decodes
`"1"` in a loop: 12/200 deep decodes fail with `RecursionError` (one thread's
`finally` restores 1000 under the other). Responsible: `_deep`,
`leanto_rt.py:788`. It also raises the limit for unrelated host code while a
codec runs, and adds 4x overhead per element (F13). Fix: set the limit once at
import (`max(current, _DEEP)`) and never lower it, or make codecs iterative.

### F8. Host `dict`s are kept as-is inside "immutable" values — type unsoundness (confirmed)

`host_boundary.py` 1: `mk_reg(d, "me")` stores the host's `dict` (`Mapping` accepts
it, pyright is happy); after `d["a"] = 99`, `reg_get(reg, "a")` is `99` (Lean: 1).
Decoded values hold plain mutable `dict`s too (`map_codec`/`set_codec` return
`out`, `leanto_rt.py:1164/1183`). Fix: decoders return `PMap(out)`; functions
storing a map parameter into a result (or all exported entry points) wrap a
non-`PMap` mapping once (`PMap(dict(m))`, O(n), documented), or type
parameters as a read-only leanto map type.

### F9. Enum constants in a list literal fail pyright strict (confirmed)

`[Kw.none, .true, .class, .import].map kwCode` prints
`kw_code(a) for a in rt.list_cons("none", rt.list_cons("true", …))`;
pyright: `Argument of type "str" cannot be assigned to parameter "x" of type "Kw"`
(`gen/probe/names.py:147`). `rt.list_cons` widens the literals. Fix: print list
literals as tuple literals (see F15) with an annotation, or `cast` when the
element type has an enum.

### F10. Invalid enum/union value from the host: functions silently return `None` — unsoundness/ergonomics (confirmed)

`color_code("blue")` → `None`, `area(Item(...))` → `None`, though typed `int`
(`host_boundary.py` 2–3). A complete `match` gets no `case _:`
(`Python.lean:861`). pyright catches it only in checked callers; JSON input is
validated, but values from an untyped layer (Django form, dict) are not. Fix:
always end a `match` with `case _: rt.unreachable()` (or
`typing.assert_never(x)`), which also makes the failure loud.

### F11. Two Lean modules can be written to one Python file — silent loss (confirmed)

`Probe.HTTPUtil` and `Probe.HttpUtil` both become `probe/http_util.py`; the second
overwrites the first (`which()` returns `"HttpUtil"`, `only_in_upper` is gone).
(The probe's second module is now `Probe.Http_Util`, which maps to the same
file: two files differing only in case cannot both be in the repository, since
macOS checkouts merge them. The case-only form is checked by
Fixtures/ModuleClash.lean.)
Field-level collisions are rejected with a clear error, module-level ones are
not. Responsible: `moduleParts`/`modulePath` (`Python.lean:92`, `1037`), `generate`
(`1174`). Fix: reject (like fields) or disambiguate; also reject paths that
differ only in case (macOS/Windows file systems).

### F12. Encoder writes strings the decoder rejects (lone surrogates) — ergonomics (confirmed)

Host strings from `surrogateescape` (filenames, env) encode as raw lone surrogates
(`'{"name":"caf\udce9",…}'`, not `\udce9` as `JSON.stringify` writes), which then
fail `.encode("utf-8")` when written out, and `decode` rejects the text
(`host_boundary.py` 6). `_js_string` exists but `_dumps` uses `json.dumps(ensure_ascii=False)`
(`leanto_rt.py:769`). Fix: raise a clear error in `_enc_str` (a Lean `String`
can't hold one), matching the decoder. Related, low: Nat fields accept negative
ints and `True` from host constructors (no `__post_init__` validation): document.

### F13. Constant-factor costs particular to the Python runtime — perf (confirmed)

`microbench.py`: `PMap` reads take a lock each: `k in m` 13x slower than a dict,
`m.get` misses 13x (Mapping.get raises/catches `KeyError`); codecs 4–5x slower
than plain `json` per element (`_deep` wrapper per nested call);
`dataclasses.replace` 1.8x a constructor call. Not asymptotic (costs.md stays
true) but map-heavy models (Paxos, Raft) pay it everywhere. Fix: `PMap.get`
override; reads without the lock when the map has never been shared across
threads (a flag set on first cross-thread use) or document; call `_enc`/`_dec`
directly in nested codecs and wrap only the top level.

### F14. Python 3.10/3.11 unsupported, not said where users look — packaging (confirmed)

Importing `tests/py/gen` under 3.10/3.11: `SyntaxError` (PEP 695 `type X = …`,
`class C[T]`), `typing.override` too. 3.12, 3.13 and 3.14: all modules import with
`-W error`. Only `runtime/py/pyproject.toml` (`>=3.12`) and design.md say so;
README/guide do not, and the generated package has no version guard. Fix:
state "Python 3.12+" in README/guide; optional `sys.version_info` check in
`__init__.py` with a clear message (3.11 is in support until 2027-10).

### F15. Readability — style (confirmed)

- List literals print as nested `rt.list_cons(a, rt.list_cons(b, …()))`
  (`nums.py u8`, `names.py:147`): unreadable, O(n²) for long literals; `(a, b, c)` would do.
- Helpers are named after the Lean specialization they came from:
  `elab_tactic_omega_omega_impl_to_string` is `List Int`'s `toString` (`nums.py`).
- Loops over a list are `i = 0; while True: if i >= len(x): return …; else: …; continue`
  rather than `for`.
- `rose_total` builds a throwaway tuple: `sum(tuple(f(x) for x in kids))`.
- Fields named like builtins (`str: str` in `lean.py`'s `Substring_Raw`) break
  `typing.get_type_hints` on the class (class namespace shadows the builtin)
  — suspected for tools like pydantic; not reproduced.

## Checked and fine (negative results)

- Numbers: 64 cases of UInt8/UInt64 arithmetic, wrap, shifts by ≥ width, Nat→UIntN
  conversions past 2^64, Int `/`/`%` (Euclidean) on signs and 2^70, bignum shifts:
  same as Lean (`Probe/Nums.lean`).
- Strings: 344 cases: `splitOn` on all a/b strings ≤ 4 × separators ≤ 2, `replace`
  (incl. empty pattern), ASCII-only `toUpper`/`isAlpha` on non-ASCII text, comparisons
  across planes (U+E000 vs 😀), utf8 sizes, `Char.ofNat` of surrogates/2^64+65: same as Lean.
- Keywords/builtins as function names (`list`, `type`, `id`, `match`, `print`, `len`),
  enum constructors `none`/`true`/`class`/`import`, union constructors `int`/`str`/
  `list`/`object`, fields named `str`/`int`: correct.
- Field names equal after snake-casing (`userId`/`user_id`, `URL`/`url`): rejected with a clear error.
- Nested `Option` at the boundary, derived `BEq` on a 5000-long chain (a loop): correct.
- JSON: escaping and map-key order match Lean's `EncodeJson` by construction
  (same rules, code point order); duplicate map keys rejected; `NaN`, non-ASCII digits,
  `0x10` rejected; surrogate-pair escapes decode to one `Char`.
- Builders: `rt.own`/`rev_own`/`stack_new` lists never escaped to a caller across
  the whole `tests/py` suite (`leakcheck_plugin.py`: 64 tests, 0 leaks).
- Import cycles: `lean.py` imports only `leanto_rt`; user modules form Lean's DAG.

## What quick-jay's in-place arrays would change

Main today represents arrays as tuples (copy per update; costs.md "Python" rows).
If Python arrays become mutable lists updated in place:
- **Equality**: `(1, 2) == [1, 2]` is `False`. Any path that returns a list where
  another returns a tuple (or a host passes a tuple) silently breaks `==`, `in`,
  map keys and derived equality. Keep one representation at every boundary;
  `leakcheck_plugin.py` is a ready check for "no list escapes".
- **Hashing**: a structure with a list field is unhashable → `HashMap`/`HashSet`
  keys with array fields crash.
- **Host aliasing** (F8 for arrays): exported functions must copy host lists
  before updating them (Own.lean's "nothing owned on entry" rule), and host
  code must not mutate a list it got back if the result shares it.
- **Types**: `tuple[T, ...]` in signatures (README example) would change to
  `list`/`Sequence`; the `cast(tuple…, list)` trick in `own`/`stack_*` must stay
  invisible to hosts.
- F2's C-recursion concern grows (list `__eq__` is C too).
- Expected gain: the documented quadratic rows (`array_push`, `array_set`,
  `pushField`, `stepLoop`, …) become linear; F13's constant factors remain.
