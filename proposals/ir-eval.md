# proposals/ir-eval.md: an evaluator for the Core IR

Status: implemented for 0.7 (`Leanto/IR/Value.lean`, `Leanto/IR/Eval.lean`,
`Leanto/IR/EvalPrim.lean`, the checker `tests/ir/Eval.lean`, lane `ir`). Not a
spec, so not in `Specs/`. The person running the release decides whether the
module is documented as public API (see "Not decided").

## Why

A wrong result from a generated backend can come from three places: the
lowering (Lean to Core IR), the printer (IR to the host language), or the
host runtime. The Lean-computed vectors (`tests/vectors/*`,
`Fixtures/Replay/*`) only ran through the generated code, so a disagreement
could not be placed. Running the same vectors through the IR gives a seventh
"target":

- a disagreement there points at the lowering or an IR pass;
- agreement clears the IR, so a remaining failure in a language is the
  printer or the runtime.

It is also the first step toward showing that an IR pass keeps meaning: a
pass is correct on a vector when the IR before and after it evaluate the
same.

## What existed (checked)

- No Core IR semantics existed. `Leanto/Machine.lean` is the tree-recursion
  loop pass (`Unrecurse`'s machine), not an interpreter; `Leanto/IR/Simplify.lean`
  rewrites but does not run code; `Leanto/Eval.lean` is `leanto eval`, which
  runs Lean's own interpreter on Lean terms and is unrelated. So this is new.
- The IR is in `Leanto/IR.lean` (`Ty`, `Lit`, `Expr`, `Stmt`, `FnDecl`,
  `Module`) and `Leanto/IR/Prim.lean` (the typed `Prim`).
- The meaning of each primitive is already written down: `Leanto/Lower/Prims.lean`
  maps each Lean function (`Nat.add`, `List.foldl`, `Std.HashMap.insert`,
  `Leanto.Nat53.add`, `Float.sqrt`, ...) to the primitive that stands for it.
  The evaluator takes those Lean functions as the meaning.
- The IR is obtained in-process by the same `lowerAll` that `dump-ir` runs.

## Values (`Leanto/IR/Value.lean`)

`Val` is untyped at run time. Each constructor is one of the Lean values an IR
`Ty` names:

| IR type | `Val` | Lean meaning |
|---|---|---|
| `nat`, `index`, `bounded false` | `nat n` | `Nat`; `Nat53` saturates (`Nat53.ofNat`) |
| `int`, `bounded true` | `int i` | `Int`; `Int53` saturates |
| `uint bits` | `uint bits n`, `n < 2^bits` | `UInt8/16/32/64` (`USize` = 64) |
| `sint bits` | `sint bits i`, `i` in range | `Int8/16/32/64` (`ISize` = 64) |
| `float` | `float x` | `Float` (Lean's functions; `Float.toString` to print) |
| `bool`, `string`, `char`, `unit` | `bool`, `str`, `char`, `unit` | `Bool`, `String`, `Char`, `Unit` |
| `list t`, `array t` | `list`, `array` | `List`, `Array` (see "Sequences") |
| `option t`, `except e a`, `prod a b` | `opt`, `exc`, `prod` | `Option`, `Except`, `Prod` |
| `map k v` | `map h` | `Std.HashMap`, by handle in the heap (below) |
| `tmap k v` | `tmap h` | `Std.TreeMap` (and `TreeSet` = a map to `Unit`), by handle |
| `named n args` | `rec_ n ctor fields` | a structure or inductive, fields by name |
| `fn` | `fn params ret body env` | a closure over a snapshot of the environment |
| `var`, `strBuf` | refused | a type parameter is not a value; `strBuf` is a backend representation |

Fixed-width values are canonical, so equality is structural. An operation
computes in Lean's own type: `sint 8 "div"` converts to `Int8`, applies
`Int8.div`, converts back.

**Two design points taken during the implementation:**

1. *Maps live in a heap.* `Std.HashMap` carries a well-formedness proof, and
   Lean rejects an inductive that contains one (the kernel's nested-inductive
   check). So `Val.map h` holds a handle, and `EvalState.heap` holds the
   `Std.HashMap`s. A new map is a new handle, so an old value still means the
   map it was. Ordered maps (`tree`) are the same.
2. *Map keys are a separate type, `Key`* (scalars and pairs of them, the
   types `Leanto.Lower.isValueKey` admits). `Key` has its own `BEq` and
   `Hashable`, so `Std.HashMap Key _` does not depend on `Val`. A key's hash is
   Lean's `hash` of the underlying type, and `mixHash` for a pair
   (`instHashableProd`), so `toList` order is Lean's for the same inserts.
   Structure and enum keys are refused (their derived `Hashable` is not
   reproduced).

## Sequences

The lowering uses list primitives on arrays too: `Array.map` is `list_map`,
`Array.getD` is `array_get_d`, and so on. In every backend a list and an array
have one representation, so the IR does not separate them where a primitive
is shared. The evaluator follows the Lean function the primitive stands for:

- a sequence primitive takes a list or an array and returns the same kind
  (`seqOf`, `seqVal`); `list_append` is an array only when both are;
- an array primitive accepts a list;
- where a value is bound (`let`, `var`, a call's arguments and result, a
  closure's result) it is coerced to the kind its IR type names (`Eval.coerce`),
  so the declared type says which kind a value is. A shallow coercion; a nested
  mismatch is coerced where it is bound.

`List.toArray` is lowered to `array_to_list` (`Leanto/Lower/Prims.lean`). On a
list the evaluator does `List.toArray` (the kind changes) and on an array
`Array.toList`. Observed: `setAlgebra`'s `t.insertMany xs.toArray` lowers to a
list-consuming insert, so the result agrees with Lean, but the name reads as
"array to list" for a list argument. Recorded for review; not a bug in what
was checked.

## Numerals at a fixed width

The lowering writes `uint32_sub (lit 65) (lit 97)`: a `Lit.nat` operand of a
fixed-width primitive is a literal of its width. The evaluator types it as
Lean's `OfNat` does (the number mod `2^bits`), both as a primitive's operand
(`EvalPrim`, `literalsAs`) and where a value is bound (`Eval.coerce`).
`of_nat`, `of_int`, `of_bool`, `of_uint` and a `pow` exponent take their
argument at its own kind, so they keep it.

## The semantics of expressions and statements (`Leanto/IR/Eval.lean`)

- `var`, `lit`, `call f args` (a user function by name), `apply f args` (a
  closure), `field e f`, `construct t c args` (fields by name), `lambda`
  (captures the environment by value), `prim op args`.
- `let_`, `var_`, `declare`, `assign` (simultaneous: every right side first),
  `if_`, `match_` (arms by constructor name; the builtin names are
  `none`/`some` (`val`), `nil`/`cons` (`head`, `tail`), `error`/`ok`,
  `true`/`false`, and `mk` for a pair), `loop` (repeats until `return_`, and
  falls off its end back to the top), `continue_`, `return_`, `unreachable_`
  (a fault).
- Environments are lists, innermost first. `let` prepends; `assign` replaces
  the first binding in place, so its length is unchanged; a block drops the
  bindings it prepended when it ends. So a name bound in a branch is not read
  after it, and an `assign` of an outer name (a join point or a loop variable)
  is.
- Fuel: one unit per `let`, `var`, `declare`, `assign`, `if`, `match`, loop
  iteration and call (default 10^8); exhausting it is a fault, so a
  non-terminating evaluation fails rather than hangs.
- Faults carry the path of functions they came through, innermost first, so a
  refusal names the function that needs the primitive.

## Primitives (`Leanto/IR/EvalPrim.lean`)

Each case is the Lean function `Leanto/Lower/Prims.lean` maps the primitive to,
on the arguments in the order that function takes them. Checked against Lean
4.36's own signatures (`#check` in the dev container), not from memory: e.g.
`List.take` takes the count first, `Array.all` takes `start` and `stop`,
`List.contains` takes the list first and `List.elem` the element first.

- `nat_*`, `int_*`, `n53_*`, `i53_*`: `Nat`, `Int`, `Leanto.Nat53`/`Int53`
  (saturating); `int_div`/`int_mod` are `Int.ediv`/`emod`, as the lowering maps.
- `uint<bits>_*`, `sint<bits>_*`: the Lean `UIntN` and `IntN` functions; a
  conversion to another width is refused where Lean has no such function.
- `float_*`: Lean's `Float` functions; `float_of_scientific` is
  `Float.ofScientific`.
- `char_*`, `string_*`, `bool_*`, `enum_eq`: Lean's functions. String positions
  are byte offsets (`String.Pos.Raw`).
- `list_*`, `array_*`, `option_*`, `except_*`, `prod_*`: Lean's functions;
  closures are applied through the evaluator (pure, so their call order does
  not change a result).
- `map_*`, `set_*`: `Std.HashMap` operations on the heap. A function that takes
  the map's contents (`alter`, `modify`, `filter`, `all`, `any`) is computed by
  evaluating the closure on the values first, then calling Lean's function with
  the decided results, so the bucket structure (and `toList`) is Lean's.
  A set is a map to `Unit`, which is how Lean defines `HashSet`.
- `tmap_*`: `Std.TreeMap` and `Std.TreeSet`. The constructors (`tmap_empty`,
  `tmap_of_list`, `tmap_set_of_list`) take the key kind first (`"nat"`,
  `"string"`, … from `Ty.orderedKind?`, `lowerOrderedPrim`); the comparator is
  dropped, since the lowering translates only the builtin `compare`
  (`orderedKeyError?`). Keys are checked against the kind.
- `panic msg dflt` is `dflt` (Lean's `panic!` returns `default`; the message
  goes to stderr). `panic_unless ok msg e` is `e`.
- Cursor and stack primitives (`index_*`, `list_at`, `list_done`, `list_drop`,
  `stack_*`) are evaluated as their passes document them. These are the
  likeliest place for a real finding, since the evaluator tests the passes.
- `*_boxed` primitives are the same Lean function as their unboxed twin:
  boxing is a representation, not a meaning.

Refused, by name, with a reason:

- the backend representation primitives (`&keep`, `&lam`, `&try`, `__adopt`,
  `__freeze?`, `__fz`, `__own?`, `consume_*`, `freeze_fields`, `strbuf_*`,
  `go_*`, and the `*_owned` variants) — the ownership and in-place passes
  (`Leanto/Own.lean`, `Leanto/InPlace.lean`) add them after lowering, and the
  checker runs only the lowering, so none appears in the fixture IR.
- `string_find`, `string_find_str`, `string_rev_find`: searches with a pattern.
  Five fixture functions use them (`StrPos`, `Perf`, `Fuzz`), with no Lean
  vector.
- A map or set keyed by a structure or an enum; `Array.eraseIdx!` out of range
  (Lean's panic value is not evaluated).

## How a vector's function is evaluated (`tests/ir/Eval.lean`)

Input: the `Fixtures` environment lowered in-process (`Leanto.Cli.loadEnv` and
`lowerAll`, what `dump-ir` runs). The dump `tests/ir/Fixtures.json` is not read:
the in-process lowering needs no JSON decoder for the whole IR.

For each case of `tests/vectors/replay.json` (Lean's own results, computed by
`tests/vectors/Replay.lean` and checksummed by `tests/vectors/SHA256SUMS`):

1. The suite gives the fixture module (`regress` → `Fixtures.Regress`, …).
2. The case text is read as a Lean expression: literals (decimal, hex,
   scientific, negative), characters and strings (Lean's escapes, with `\x`
   **decimal**: the case texts write `escape c` = `"\x" ++ toString c.toNat`),
   operators (`+ - * / % ^`), tuples, lists, arrays, `⟨…⟩`, `some`, `none`,
   `{}`, `HashMap.ofList`, `(m)[k]?`, `.ctor` names, and calls of the module's
   functions. Each argument is elaborated at the type of its parameter: a
   numeral at `UInt8` is `UInt8.ofNat`, at `Float` it is `Float.ofScientific`,
   a list literal at an `Array` type is the array (the generated names write
   `[]` for `#[]`), `^` at `Int` is `Int.pow`, at `UIntN` it is `UIntN.pow`.
3. The function is called in the evaluator. Its result is encoded as the
   `Enc` instances of `Fixtures/Replay.lean` do, by the **declared** type (so
   `[…]` or `#[…]` by the type, whatever the value's kind), and compared with
   Lean's string.

Outcomes: `agree`; `disagree` (failure); `failed`, an evaluator fault the IR
must not produce (failure); `refused`, a construct with no faithful meaning
(named, not a failure); `not read`, a case text the reader does not elaborate
(named, not a failure). The checker also runs a static pass over the whole
fixture IR: each primitive used there, probed with undefined arguments, is
reported as evaluated or not, and the functions that use one that is not are
listed.

## Result (0.7, this checkout)

Fresh `replay.json` (9,244 cases; the committed `SHA256SUMS` matches it):

| suite | cases | agree | disagree | failed | refused | not read |
|---|---:|---:|---:|---:|---:|---:|
| regress | 151 | 145 | 0 | 0 | 5 | 1 |
| collections | 43 | 37 | 0 | 0 | 4 | 2 |
| numbers | 23 | 23 | 0 | 0 | 0 | 0 |
| floatColl | 21 | 21 | 0 | 0 | 0 | 0 |
| float | 230 | 230 | 0 | 0 | 0 | 0 |
| intn | 240 | 240 | 0 | 0 | 0 | 0 |
| semantics | 8,478 | 8,474 | 0 | 0 | 4 | 0 |
| orderedMap | 41 | 41 | 0 | 0 | 0 | 0 |
| uintFloat | 17 | 17 | 0 | 0 | 0 | 0 |
| **total** | **9,244** | **9,228** | **0** | **0** | **13** | **3** |

Primitives: 412 used in the fixture IR, 409 evaluated, 3 not (`string_find`,
`string_find_str`, `string_rev_find`); 5 functions use them.

Negative control: one expected value changed in a scratch copy gives
`DISAGREE regress: isOdd 3` and exit 1.

## Decisions, and the alternatives

1. **Where the evaluator lives.** `Leanto/IR/*.lean`, in the `Leanto`
   library, so a later IR-pass proof can import it. Alternative: under `dev/`.
   Adding an importable module changes no generated code (`bin/gen-diff` is
   byte-identical).
2. **Universal values; Lean's functions are the meanings.** Alternative: a typed
   interpreter with dependent types per primitive. Rejected: a universal value
   plus a Lean call per primitive is smaller and is the Lean function.
3. **Input: in-process lowering.** The checker runs what `dump-ir` runs, so the
   evaluated IR is the IR the backends print. Alternative: a JSON decoder for
   `tests/ir/Fixtures.json`. Rejected for now: it needs a decoder for the whole
   IR, a new place for a bug to hide, and the lowering takes about 7 seconds.
4. **Maps and sets on a heap, keys in `Key`** (see "Values").
5. **Refusal, not approximation.** Anything without a faithful meaning is
   refused with its name, as the promise requires.
6. **The reader and the `Enc` mirror live with the checker**, not the library:
   they serve the replay suites' text format, not the IR. A named type's result
   is refused (its own `Enc` instance is not known to the checker).
7. **Lane `ir`.** It runs the checker over the lane's `replay.json`, in about
   15 seconds: under the one-minute bar, so it is a `bin/test` lane. It is added
   to `REQUIRED` in `bin/stamp` and to the CI lane matrix (`slow.yml`), so a
   stamp must list it.
8. **A comparator argument is not read** (see `tmap_*`): the lowering admits only
   the builtin `compare`, so the order is `Key.cmp`. Stated as an assumption the
   lowering enforces, not checked by the evaluator.

## Not decided

- Whether the `Leanto.IR.Eval*` modules are documented as public API of the
  `Leanto` library (a host could import them). Nothing in generated code or the
  promise changes either way.
- Whether to implement the three pattern-based string searches (5 fixture
  functions, no Lean vector) now or in a later release.
- Whether `bin/stamp`'s `REQUIRED` list should carry `ir` before the next
  release: it does here, so every stamp must list it.

## Follow-up: searches, structure keys, reader, the VERINA corpus

Status: a design note written before the follow-up's code. Same rules as the
first part: a decision the person owns would be asked; these are not.

### String searches (`string_find`, `string_find_str`, `string_rev_find`)

Their meaning is Lean's, read from the toolchain's `Init/Data/String/Search.lean`
and `Slice.lean` (the lowering's `stringSearchFn?` table gives the shapes):

- `string_find s pred q` is `String.Pos.find?` with a `Char → Bool` pattern:
  the first character at or after byte offset `q` that satisfies `pred`,
  as an `Option` of its offset (`none` if no such character). The closure is
  applied through the evaluator.
- `string_find_str s pat q`: the same with a `String` pattern: the first byte
  offset `p ≥ q` at which `pat` occurs (a character boundary), or `none`. An
  empty pattern matches at `q`.
- `string_rev_find s pred q` is `Pos.revFind?` with a `Char → Bool` pattern:
  the last character that ends at or before `q` and satisfies `pred`, as the
  `Option` of its start offset, searching backwards.

A position that is not a character boundary is refused (Lean's `Pos` is always
valid; the IR could hand over an invalid one only by a lowering bug, which
the checker would then show). The lowering's `option_get_d` on `string_find`
gives `String.find`'s default (the end position).

### Structure and enum keys (derived `BEq`, `Hashable`)

Lean's derived `Hashable` (`Lean/Elab/Deriving/Hashable.lean`, read from the
toolchain): for a constructor with index `i` and fields `a₁…aₙ`, the hash is
`mixHash (…mixHash (UInt64 i) (hash a₁)…) (hash aₙ)`; an enum constructor is
just `UInt64 i`. Derived `BEq` is structural. Keys are checked for the value-key
types as before; a field whose type is itself a key type is hashed by its own
derived or builtin hash.

The evaluator knows each constructor's index and each structure's declared
field order from the IR's `TypeDecl`s (`Program` gains a layout table). A key
`Key.rec ty ctor idx fields` (fields in declared order) is built from a
`rec_` value. Only value keys (scalars, pairs, structures and enums whose
fields are value keys) are admitted; anything else is still refused.

### Reader: method calls and one lambda

- `e.f args` (for example `(m).getD k d`, `(xs).map (·.a.b)`): the receiver is
  elaborated first, at the type of the function that produces it
  (`tyOfTerm`), and the method is a named Lean function of that type:
  `HashMap`/`TreeMap` (`getD`, `get?`, `contains`, `size`, `isEmpty`, …),
  `List`/`Array` (`map`, `filter`, `length`, …), or a field of a structure.
  An unknown method is unread, not guessed.
- `(· .a.b)` and `(fun x => …)` with a body the reader elaborates at the
  element type: only field paths and `toNat`/`toInt` conversions; anything else
  is unread.

### The VERINA corpus (`corpus/`)

Each task `verina_*` has `Lean`-computed results in `corpus/vectors/<id>.json`
(`{args, result}` per test, encoded by `corpus/Corpus/Enc.lean`) and its
implementation in `Corpus.Verina.<id>`, whose exported function is named in
`manifest.json`. The corpus runner:

- lowers each task with `loadEnv` + `lowerAll`, as `dump-ir` does (one task at
  a time, so one task's error does not hide another's);
- decodes each case's JSON arguments by the IR parameter types with the
  encoding of `Corpus.Enc` (integers as decimal strings, `Option` as `null`
  or the value, a nested option boxed as `{"some": …}`, `Except` as
  `{"ok"|"error": …}`, `Char` as a one-character string, `Float` as
  `0x`+16 hex digits of its bits, pairs as two-element arrays);
- runs the function in the evaluator and encodes the result the same way; the
  two JSON values are compared structurally (`Lean.Json` equality);
- counts agree, disagree, failed, refused (named), and not run (no lowering,
  or no harness type: a user structure, a generic function, `Int8`, a map).

It is a documented command, not a lane: the run needs the Corpus library
built and lowers 170 modules one by one, which takes several minutes (measured
in the summary). A disagreement is a lowering-bug candidate; the minimal repro
gives the function, the input, Lean's JSON value and the evaluator's, and a
guessed cause, labelled as a guess. No lowering is changed by this task.

### Result of the follow-up

Replayed vectors (`tests/vectors/replay.json`, 9,244 cases): all agree; nothing
refused, nothing unread (`leanto-ir-eval`, lane `ir`).

- The three string searches are implemented as Lean's `Pos.find?`,
  `Pos.find?` with a string pattern, and `Pos.revFind?` (see above).
- Structure and enum keys use Lean's derived `Hashable`; the layouts come from
  the IR's type declarations. A structure's key ignores its constructor name
  (the IR says `mk`, a literal the checker builds says "").
- Reader: method calls on a receiver of known type (map and ordered map
  `getD`/`get?`/`contains`/`size`/`isEmpty`, list `length`/`map`, `toNat`, a
  structure's field), and `(· .a.b)`. Unread now: none in the replay suites.
- The `Enc` instances of `Fixtures/Replay/Regress.lean` (`Wide`, `Narrow`) are
  mirrored by hand from their text. A named type without a mirror stays refused.
- `array_erase_idx_bang` out of range is `#[]` (Lean's `panic!` returns
  `default`, and the default Array is empty).

VERINA corpus (`corpus/eval.mjs`, 170 vendored tasks): 963 cases agree, 0
disagree, 0 failed, 0 refused; 18 not run, in six tasks with stated reasons
(`corpus/README.md`). No disagreement, so no lowering-bug candidate.

Observation (not changed here): when a helper fails to lower, `lowerAll` still
emits its caller, which then calls a function absent from the IR (`mostFrequent`
calls `getMaxFrequency`, whose `Std.HashMap.toList` is refused). `dump-ir`
treats any error as "not lowered", so the caller never reaches a backend; the
evaluator's in-process use must do the same, and does.
