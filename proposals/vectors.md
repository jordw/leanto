# `leanto vectors`: conformance vectors for a host's own functions

Status: design (0.7 work, milestone M2's unfinished part). First slice:
TypeScript replay, the smallest useful type set. Not a Spec: nothing here
changes `Specs/` or the promise; it adds a way to check the promise in a
host repository.

## The problem

leanto's guarantee is that generated code behaves exactly like the Lean it
came from. leanto checks that on its own fixtures (`tests/vectors/`,
`Fixtures/Replay/`), with expected values computed by Lean. A host project
gets no such check: its own exported functions are only tested by hand-written
expectations, which are the thing leanto exists to avoid. `leanto eval`
answers one call at a time; nothing generates many inputs for every
`@[leanto]` function and replays them in the host's test runner.

`leanto vectors` does that. For each exported `@[leanto]` function of a host
module it draws inputs from a seed, has **Lean** compute the results, writes
them as JSON lines in the generated codecs' format, and emits a test file in
the host's language that replays every line against the generated code.

## CLI

```
leanto vectors <Module> [--seed N] [--count N] [--out DIR] [--ts DIR] [--fn NAME]...
```

- `--seed N` (default 1): the generator's seed. The same seed, count and
  Lean code give the same file, byte for byte. Each function draws from its
  own stream, seeded from `--seed` and a hash of the function's name, so
  adding a function never changes another function's vectors.
- `--count N` (default 100): vectors per function. Must be at least 1.
- `--out DIR` (default `vectors`): where the files go. Written through the
  same `writeOut` as `leanto gen` (its `.leanto-files` manifest; no writes
  outside `DIR`, no symlinks followed).
- `--ts DIR`: the TypeScript tree `leanto gen <Module> --to ts` wrote
  (with `--ts-imports ts`, the default). When given, the TypeScript replay
  test is written to `DIR/<Module>.test.ts`, importing from `DIR`'s relative
  path to that tree. Other languages get their own flag later; the vector
  file is the same.
- `--fn NAME` (repeatable): only these functions (Lean names, as
  `leanto list` prints them). Default: every exported function of the
  module and of the modules it imports.

Exit status: 0 when every selected function was generated. If any selected
function is refused (below), leanto prints each refusal with its location
and reason, writes **nothing**, and exits 1. A refusal is never a silent
skip: a host that stops being able to check a function should hear about
it. `--fn` narrows the set.

## How it works

1. **Shape of each function.** `lowerModule` (the `gen` path) gives the Core
   IR. Each exported `FnDecl` has its parameter and result types as `IR.Ty`,
   and the `TypeDecl`s they name. Everything the generator needs is there:
   no second reading of Lean's types.
2. **Support check.** Each function and each type it names is checked
   against the slice below. A function that fails gets a refusal (its
   location, `FnDecl.source`, and the first reason found).
3. **A Lean program.** leanto writes one Lean file, run by `lean --run` in
   the same way `leanto eval` runs its program (`Leanto/Cli.lean`,
   `evalProgram`), which:
   - imports the host module and `Leanto.Vectors` (a new library module,
     `Leanto/Vectors.lean`: a SplitMix64 generator and combinators);
   - derives `EncodeJson`/`DecodeJson` for the types it uses that have none
     (the same derivations as `leanto eval`, `evalDerivations`, extended to
     every type the functions name);
   - defines one generator per named type, from its IR: a structure's
     fields in order, an enum's constructors by uniform choice, and the
     builtin combinators for the rest;
   - for each function, draws `count` argument tuples, calls the function,
     and prints one line: `{"fn": …, "args": [...], "result": …}`, every
     value by `encodeJson`.
   The expected `result` is therefore Lean's own evaluation of the Lean
   function on the drawn arguments. leanto writes no expected value itself.
4. **Output.** `DIR/<Module>.jsonl`: one line per vector, functions in
   name order, vectors in draw order. The file is language-neutral: a
   replay in any language decodes `args` with its generated decoders, calls
   the function, encodes the result with its encoder, and compares the JSON
   value with `result`.

### Input generation (slice 1)

All draws come from the stream. The generator is not `Plausible` (a new
dependency, and its shrinking and sampling are not the thing needed here);
it is a few lines of Lean in leanto, deterministic by construction.

| Type | Draw |
|---|---|
| `Nat` | 50%: below 16; 40%: below 2^16; 10%: below 2^64 |
| `Int` | a `Nat` draw, negated half the time |
| `Bool` | a fair coin |
| `UIntN` (8–64) | the low N bits of a 64-bit draw |
| `String` | 0–12 code points from a fixed alphabet: letters, digits, space, the JSON escapes (`"`, `\`, tab, newline), `é`, `ß`, `日`, `😀`, DEL, U+0001 |
| `List α`, `Array α` | length 0–8; one time in eight, 0–24 |
| `Option α` | `none` 1 time in 4 |
| enum `E` | a uniform choice among its constructors |
| structure `S` | each field drawn in declaration order |

The `Nat` and string mixes are chosen so small boundary values (0, 1, empty
strings, the empty list) come up in every run; a run of a few hundred
vectors is expected to hit them. A bias table is not part of the format and
may change, but a change is a change to every host's vectors: it is a
breaking change to the file's contents, recorded in the changelog.

### The vector format

```json
{"fn":"Examples.Cart.subtotal","args":[[{"sku":"a","unitCents":"250","qty":"3"}]],"result":"750"}
```

- `fn`: the Lean name. `args`: one JSON value per parameter, in order, in
  `encodeJson`'s format (Nat and Int as decimal strings, structures as
  objects with Lean's field names, enums as their constructor names, Option
  as `null` or the value, as `Leanto/Json.lean` defines). `result`: the
  result, the same way.
- No header, no comments, one object per line, `\n`-terminated.

Values that are not in the format (a `Float` NaN, a `Char` surrogate) do
not occur in slice 1.

## The TypeScript replay test

`DIR/<Module>.test.ts`, written by leanto (not edited by hand), run by
**node's built-in test runner** (`node --test`). The host layout needs no
test dependency: `apps/billing/check/conformance.test.ts` already uses
`node:test` with type stripping (Node 22.18 or 23.6 and later run `.ts` directly;
the container runs Node 24). The test:

- imports `rt` from the generated `runtime.ts`, each function from its
  module, and each codec it needs (`TSCodec.codecOf`: the same codec
  expressions the generated codec files use, so `rt.listCodec(LineItemCodec)`
  and so on);
- reads `./<Module>.jsonl` next to itself;
- for each function, one `test(...)`: for every vector of it, decodes the
  arguments with the codecs, checks that encoding them again gives the
  vector's `args` back (the codecs round-trip Lean's JSON), calls the
  function, and asserts that `ret.encode(result)` deep-equals `result`
  (`assert.deepStrictEqual`, the message names the function, the index and
  the line);
- fails if a line names a function the test does not replay, or if a
  function has no line.

The test is strict TypeScript; it type-checks under the strict settings
`tests/ts/tsconfig.json` uses.

## Refusals (slice 1)

leanto refuses, with a reason, a function that has any of:

- type parameters (`def f {α} ...`): needs a codec and generator per type
  argument; a later slice;
- hypotheses or refined parameters (`FnDecl.requires` non-empty: a proof
  argument, `Fin n`, `{x // p x}`, `Vector α n`): the vectors would need a
  precondition check (below);
- a curried result (`FnDecl.curried > 0`): a function returned as a value;
- a parameter or result of a type outside the slice.

and any type it names that is:

- a union (an inductive with fields) or a type with type parameters;
- recursive (a field reaches the type itself): a generator would not
  terminate without a depth bound;
- a structure with invariants (`Module.invariants`), whose values a random
  field draw would break;
- a structure with a refined field (`Refine` other than `plain`).

Types outside the slice, refused by name: `Char`, `Float`, `Int8`..`Int64`,
`ISize`, `USize`, `Unit`, `Except`, pairs, `Std.HashMap`, `Std.HashSet`,
`Std.TreeMap`, `Std.TreeSet`, `Vector`, `Nat53`/`Int53` (bounded), functions,
and `String` buffers. Each is a later slice with its generator and its
codec check; none is guessed at here.

## Preconditions and subtypes (designed, not built)

A function with a decidable precondition (`(h : n > 0)`) or a subtype
argument (`{n : Nat // n > 0}`) is the case where a draw can be outside the
function's domain. The plan: draw the carrier, decide the predicate in Lean
(`decide`, through the instance Lean finds for it at generation time), and
keep the draw only when it holds, up to 100 tries per vector; the vector
then records the kept argument, so the replay checks it too. A predicate
with no `Decidable` instance, or one that holds on fewer than 1 draw in 100,
is refused with that reason. The host's test then runs the same
precondition check, which the decoders already do for subtypes
(`Invariant`, docs/design.md §3.5). A `Fin n` argument is a draw below `n`.
None of this is in slice 1.

## What is left out

- Other languages' replay tests (Ruby, Python, Java, Go, Rust): the file
  format is ready; each runner is a later step, after TypeScript proves the
  shape.
- Generics, unions, recursive types, refined and bounded types, the types
  listed above (refused, not skipped).
- Shrinking and coverage guidance. A failing vector is reported as drawn;
  a host can shrink it by hand with `leanto eval`.
- Effects and host-side errors: a function's panic or out-of-range
  `get!` returns Lean's default on both sides and is compared as such;
  exceptions in host code are not vectors (tests/ts's hand-written tests
  keep them).
- Timeouts: a function that does not terminate on a draw makes `leanto
  vectors` hang. Accepted for now; a per-vector timeout belongs with the
  Lean-side runner.
- Committing the vectors. They are deterministic, so a host may commit them
  to review a change in Lean's results, or generate them in CI; leanto does
  not decide.

## Decisions and alternatives

- **Generator in leanto, not Plausible.** Plausible would add a dependency
  to every host and a second source of randomness whose sequence can change
  across releases. A 30-line SplitMix64 with a fixed draw order does not.
  The cost is that `Plausible`'s shrinking is absent (see above).
- **Generate from the IR, not from Lean's `Expr`.** The IR already has the
  same types the codecs use, with the refinements the codecs check; generating
  from it means the vectors and the generated codecs agree on what a value
  is. The Lean side still builds the values with Lean's own constructors and
  computes results with Lean's own functions.
- **Refuse, do not skip.** Skipping an unsupported function would quietly
  shrink the checked surface. The `--fn` flag gives the host an explicit
  choice.
- **One file per module, one JSON line per vector.** Matches the existing
  `tests/vectors/*.json` shape and is trivial to read from any language.
- **`--ts DIR` names the generated tree instead of copying it.** The test
  is written where the host's tests live; the generated code stays where
  `leanto gen` put it.
- **Expected values are never typed.** The test and the file contain no
  number a person wrote; the only expected values are `result`, from Lean.

## Verification (as built)

`tests/conformance/run.sh` (lane `ts`, `bin/test`), on `Examples.Cart`:

- the vectors for the same seed are byte-identical across two runs;
- the replay (`node --test`) passes all 400 vectors (`subtotal`, `tierPct`),
  and the replay file type-checks under `tests/ts/tsconfig.json`'s strict
  settings;
- negative control: a copy with one expected value (`tierPct`, +1) makes the
  replay fail, naming `Examples.Cart.tierPct`;
- refusal: `Examples.Money` (with `Char`, `Int64`, `Float` parameters) is
  refused, every function with its reason, exit 1, and no output directory.
  `Examples.Semver` (a union) and `Examples.Validators` are refused the same
  way when run by hand. A generic function's refusal is not in any check yet.
- `bin/gen-diff 1433c4aa7`: byte-identical (968 files), with the TypeScript
  refactor (`fnIdents`, `codecTypes`) and the vectors command in the tree
  (the command emits no generated code).
