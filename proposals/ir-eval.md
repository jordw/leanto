# proposals/ir-eval.md: an evaluator for the Core IR

Status: proposed (agent work for 0.7; not a spec, so not in `Specs/`).
Owner of the decision: the person running the 0.7 release.

## Why

A wrong result from a generated backend can come from three places: the
lowering (Lean to Core IR), the printer (IR to the host language), or the
host runtime. Today the Lean-computed vectors (`tests/vectors/*`,
`Fixtures/Replay/*`) only ever run through the generated code, so a
disagreement cannot be placed. An evaluator for the Core IR, written in Lean,
gives a seventh "target" that runs the same vectors through the IR itself:

- a disagreement there points at the lowering or an IR pass;
- agreement clears the IR, so a remaining failure in a language is the
  printer or the runtime.

It is also the first step toward showing that an IR pass keeps meaning: a
pass is correct on a vector when the IR before and after it evaluate the
same.

## What exists (checked)

- No Core IR semantics exist. `Leanto/Machine.lean` is the tree-recursion
  loop pass (`Unrecurse`'s machine), not an interpreter; `Leanto/IR/Simplify.lean`
  rewrites but does not run code; `Leanto/Eval.lean` is `leanto eval`, which
  runs Lean's own interpreter on Lean terms and is unrelated.
- The IR is in `Leanto/IR.lean` (`Ty`, `Lit`, `Expr`, `Stmt`, `FnDecl`,
  `Module`) and `Leanto/IR/Prim.lean` (the typed `Prim`, 236 constructors plus
  the `float_`, `tmap_`, `uint<bits>_`, `sint<bits>_` families).
- The meaning of each `Prim` is written down already: `Leanto/Lower/Prims.lean`
  maps each Lean function (`Nat.add`, `List.foldl`, `Std.HashMap.insert`,
  `Leanto.Nat53.add`, `Float.sqrt`, ...) to the primitive that stands for it.
  The evaluator takes those Lean functions as the meaning, so the expected
  behaviour of a primitive is Lean's.
- `dump-ir` prints the same `Module`s as JSON (`leanto dump-ir <Module>`,
  `tests/ir/Fixtures.json`).

## The semantics

### Values

A universal value type `Val` (the evaluator is untyped at run time; the IR's
`Ty`s are used only where the checker needs them):

| IR type | `Val` | Lean meaning |
|---|---|---|
| `nat`, `index` | `nat n` | `Nat` (unbounded) |
| `int` | `int i` | `Int` |
| `bounded true/false` | `nat`/`int` below `2^53` | `Leanto.Nat53`/`Int53`: saturating `ofNat`, `ofInt` |
| `uint bits` | `uint bits n`, `n < 2^bits` | `UInt8/16/32/64` (`USize` = 64); wraparound is Lean's |
| `sint bits` | `sint bits i`, `i` in range | `Int8/16/32/64` (`ISize` = 64); wraparound is Lean's |
| `float` | `float x` | `Float` (IEEE-754; Lean's own functions) |
| `bool`, `string`, `char`, `unit` | `bool`, `str`, `char`, `unit` | `Bool`, `String`, `Char`, `Unit` |
| `list t` | `list (List Val)` | `List` |
| `array t` | `array (Array Val)` | `Array` |
| `option t` | `opt (Option Val)` | `Option` |
| `except e a` | `exc (Except Val Val)` | `Except` |
| `prod a b` | `prod Val Val` | `Prod` |
| `map k v` | `map (Std.HashMap Val Val)` | `Std.HashMap`; `Hashable Val` mirrors Lean's instance for each value-key type (below) |
| `named n args` | `rec n ctor (fields : List (String × Val))` | a structure or an inductive, fields by name (as `Expr.construct`) |
| `fn` | `fn params body env` | a closure over a snapshot of the environment |
| `tmap` | refused | ordered maps are not evaluated yet (no vector needs them) |
| `var`, `strBuf` | refused | a type parameter is not a value; `strBuf` is a backend representation |

Fixed-width values are kept canonical (`uint` in `[0, 2^bits)`, `sint` in its
range), so equality is structural. An operation computes with Lean's own
type: `sint 8 "div"` converts to `Int8`, applies `Int8.div` and converts back.
This removes any second copy of the wraparound rules.

### Expressions and statements

- `var`, `lit`, `call f args` (a user function by name), `apply f args` (a
  closure value), `field e f` (a structure field by name), `construct t c args`
  (fields by name), `lambda` (captures the current environment by value).
- `prim op args`: the table in "Primitives" below.
- `let_`, `var_`, `declare`, `assign` (simultaneous: every right side is
  evaluated before any target is bound), `if_`, `match_` (arms by constructor
  name, fields bound by name, `default` when no arm matches), `loop` (repeats
  until `return_`), `continue_` (back to the innermost `loop`), `return_`,
  `unreachable_` (a fault: the evaluator reports it; the lowering must never
  produce a reachable one).
- A `declare`d name is unbound until assigned; reading it first is a fault.
- Calls are by value. Function bodies run in a fresh environment with the
  parameters bound.
- Fuel: every statement and call spends one unit of a per-case budget
  (default 10^8). Exhausting it is a fault, so a non-terminating evaluation
  fails instead of hanging.

### Primitives

Each primitive's meaning is the Lean function it stands for in
`Leanto/Lower/Prims.lean`, applied to the values of its arguments in order
(type arguments and proofs are already dropped by lowering). The families:

- `nat_*`, `int_*`, `n53_*`, `i53_*`: `Nat`, `Int`, `Leanto.Nat53`, `Leanto.Int53`.
- `uint<bits>_*`, `sint<bits>_*`: the Lean `UIntN` and `IntN` functions, through
  the `Int`/`Nat` value (canonical). `to_sint<n>`/`to_uint` between widths
  follow `Int8.toInt16` etc. as Lean has them.
- `float_*`: Lean's `Float` functions. Printing is `Float.toString`.
- `char_*`, `string_*`, `bool_*`, `enum_eq`: Lean's `Char`/`String`/`Bool`.
- `list_*`, `array_*`, `option_*`, `except_*`, `prod_*`: Lean's `List`,
  `Array`, `Option`, `Except`, `Prod` functions; higher-order primitives
  apply their closure argument through the evaluator.
- `map_*`, `set_*`: `Std.HashMap` operations, with `Hashable Val` and
  `BEq Val` defined to be Lean's own `hash` and `==` of the underlying value
  for value-key types (scalars, pairs). Iteration order of `toList` and
  `keys` is then Lean's, because it is a function of those hashes and of
  `Std.HashMap`'s code. Keys of other types are refused.
- `panic msg dflt`: the result is `dflt` (Lean's `panic!` returns `default`).
  The message goes to stderr in Lean; the checker does not compare it.
- Cursor and stack primitives introduced by the IR passes (`index_*`,
  `list_at`, `list_done`, `list_drop`, `stack_new/push/top/pop/take`):
  evaluated as the pass documents them (`Leanto/IR.lean` "List cursors";
  `Leanto/Unrecurse.lean`). A pass's own meaning is then part of what the
  evaluator tests, so these are the most likely place for a real finding.

Refused, with the name and a reason (never approximated):

- Backend representation primitives: `&keep`, `&lam`, `&try`, `__adopt`,
  `__freeze?`, `__fz`, `__own?`, `consume_arg`, `consume_ret`, `freeze_fields`,
  `strbuf_*`, `go_*`, the `*_owned`, `*_boxed` and `*_both`/`*_in`/`*_out`
  variants that only the backends' calling conventions need (their Lean
  meaning is the unboxed primitive's, so the evaluator uses that one; the
  `_boxed` helpers are refused until a vector needs them).
- Any primitive the table does not give a meaning to yet. The checker lists
  each one, and the function that needs it.

### How a vector's function is evaluated

Input: the IR of the `Fixtures` environment, in-process (the `lowerAll` that
`dump-ir` prints). Alternatives considered below.

For each case of `tests/vectors/replay.json` (Lean's own results, written by
`tests/vectors/Replay.lean` and checksummed by `tests/vectors/SHA256SUMS`):

1. The suite gives the module (`regress` → `Fixtures.Regress`, and so on).
2. The case's source text names a function of that module and its
   arguments. The checker parses each argument **by the function's IR
   parameter type**: numbers (wrapped to `uint`/`sint` width as Lean's
   literals are), `true`/`false`, `"…"` and `'c'` with Lean's escapes,
   `[…]`, `#[…]`, `none`, `(some x)`/`some x`, `(a, b)`, `⟨a, b⟩` for a
   structure or pair, and decimal `Float` literals. Anything else is refused
   with the argument's text.
3. It runs `call f args` and encodes the result by the IR return type with the
   mirror of `Enc` in `Fixtures/Replay.lean` (`Nat`, `Int`, `Bool`, quoted
   `String`, `Char`, `UIntN` as `toNat`, `IntN` as `toInt`, `Float` with
   `Float.toString`, lists, arrays, options, pairs). A result type with its
   own `Enc` instance (a user structure, `Except`) is refused, since the
   checker cannot know that instance's format.
4. It compares the strings. Agreement, disagreement, and refusal are counted
   per suite. A disagreement or fault fails the check (exit 1); a refusal does
   not, but is listed with its reason.

Vector programs that are not replay suites (`tests/vectors/Paxos.lean`,
`Raft.lean`, ...) compute with their own `main`, not a function of a suite.
They are not evaluated by this design; the report lists them as not covered.

## Decisions, and the alternatives

1. **Where the evaluator lives.** `Leanto/IR/Eval.lean` and
   `Leanto/IR/EvalPrim.lean`, in the `Leanto` library, so a later IR-pass proof
   can import it. Alternative: under `dev/`. Adding an importable module
   changes no generated code (`bin/gen-diff` must stay byte-identical).
2. **Universal values, Lean's functions as meanings.** Alternative: a typed
   interpreter with dependent types per primitive. Rejected: a universal value
   plus per-prim Lean calls is smaller and keeps the meaning the Lean function.
3. **Input: in-process lowering.** The checker runs what `dump-ir` runs, so
   the IR evaluated is exactly the IR the backends print. Alternative: decode
   `tests/ir/Fixtures.json`. That needs a JSON decoder for the whole IR (a
   new code path that could hide a bug) but avoids the lowering time. The
   checker records how long the lowering takes; if it is too slow for the lane,
   a decoder is the next step.
4. **Maps** use Lean's `Std.HashMap` over `Val` with Lean's hash, rather than
   association lists, so `toList`-order results agree with Lean. Alternative:
   refuse order-dependent primitives. Taken: order is Lean's and reproducible.
5. **Refusal, not approximation.** Anything without a faithful meaning is refused
   with its name, as the promise requires. The first version covers the
   primitives the replay suites reach; the report says which are not.
6. **The checker's parser and encoder** live with the checker
   (`tests/ir/Eval.lean`), not in the library: they serve the replay suites'
   text format, not the IR.
7. **Lane.** The checker runs in `bin/test` as a lane only if it finishes in
   about a minute. Otherwise it is a documented command.

## Not decided

Nothing here changes the public API of generated code or the promise. The
evaluator is a new importable module of the `Leanto` library; whether a
release should document it as public API is for the person running the
release (it is not in this change).
