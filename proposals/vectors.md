# `leanto vectors`: conformance vectors for a host's own functions

Status: slice 2 (0.7 work, milestone M2's unfinished part). Slice 1 (merged,
fcb96b9ad): TypeScript replay of scalars, strings, structures, enums, `Option`,
`List`, `Array`, `UIntN`. Slice 2 (this revision): the file header and the
draw version, `--check`, `--skip-refused`, preconditions from type invariants,
`Char`, `Int8`..`Int64`, `Float`, and unions. Not a Spec: nothing here
changes `Specs/` or the promise; it adds a way to check the promise in a
host repository.

## The problem

leanto's guarantee is that generated code behaves exactly like the Lean it
came from. leanto checks that on its own fixtures (`tests/vectors/`,
`Fixtures/Replay/`), with expected values computed by Lean. A host project
gets no such check. `leanto vectors` gives it one: for each exported
`@[leanto]` function of a host module, Lean draws inputs from a seed, computes
the results, and writes them as JSON lines in the generated codecs' format; a
test in the host's language replays them against the generated code.

Hosts **commit** the vector file. It is deterministic, so a change in Lean's
results (or in the draws) shows up as a diff in review, and `--check` in CI
says whether the committed file is what Lean gives now.

## CLI

```
leanto vectors <Module> [--seed N] [--count N] [--out DIR] [--ts DIR]
               [--fn NAME]... [--skip-refused [--allow-partial]]
               [--timeout SECONDS] [--check]
```

- `--seed N` (default 1) and `--count N` (default 100): see "How it works".
- `--out DIR` (default `vectors`): where the files go, through `writeOut`
  (its `.leanto-files` manifest; no writes outside `DIR`, no symlinks followed).
- `--ts DIR`: the TypeScript tree `leanto gen <Module> --to ts` wrote, with
  `--ts-imports ts` (the default). The replay test is written to the `--out`
  directory, as `<Module>.test.ts` beside the vector file (not into the
  `--ts` tree), importing from the relative path to that tree.
- `--fn NAME` (repeatable): only these functions (Lean names, as
  `leanto list` prints them). Default: every exported function of the module
  and of the modules it imports.
- **Refusals.** A function that cannot be drawn from is *refused*, with its
  location and the reason. By default one refusal refuses the whole run:
  each refusal is printed, nothing is written, exit 1. `--skip-refused` drops
  each refused function, prints it with its reason, writes the rest, and exits
  1 (a skipped function is a checked-surface loss, so the run is a failure
  unless asked otherwise). `--allow-partial` with `--skip-refused` makes that
  run exit 0. (Reading of the decision: with `--skip-refused` the files are
  written even though the exit is 1, so a CI job can inspect them.)
- `--timeout SECONDS` (default 120, 0: no limit): kill the Lean program
  after that long. A function that hangs or dies on a huge draw (building a
  list of 2^64 elements, say) is reported with the timeout or exit
  code/signal, the function and the draw it was on (the program prints and
  flushes a progress marker before each draw), and nothing is written.
- `--check`: regenerate everything in memory and compare it with the files
  already in `--out DIR` (`<Module>.jsonl`, and `<Module>.test.ts` with `--ts`).
  Writes nothing. Exit 0 when every file is byte-identical; exit 1 otherwise,
  naming each file that differs, the header fields that differ (for example
  `dist`), and the first differing line. A missing file is a difference.
  (Regenerating in memory instead of in a temporary directory is the same
  comparison with nothing to clean up.)

## How it works

1. **Shape of each function.** `lowerModule` (the `gen` path) gives the Core
   IR. Each exported `FnDecl` has its parameter and result types as `IR.Ty`,
   and the `TypeDecl`s they name, with their `Module.invariants`.
2. **Support check.** Each function and each type it names is checked
   against the slice (Plan.lean, `refusal`). Preconditions from invariants
   are part of the check (below).
3. **A Lean program.** leanto writes one Lean file, run by `lean --run` as
   `leanto eval` runs its program. It imports the host module and
   `Leanto.Vectors` (`Leanto/Vectors.lean`: SplitMix64 and the generators).
   It derives `EncodeJson` where missing, defines one generator per named
   type from its IR, and for each function draws `count` argument tuples from
   the function's own stream, calls the function, and prints one line per
   vector with `Leanto.encodeJson` of every argument and of the result. The
   expected `result` is Lean's own evaluation; leanto writes no expected value.
   A function whose precondition cannot be met prints one refusal line instead.
   Warnings are disabled (`lean --run` prints them to standard output).
4. **Output.** `DIR/<Module>.jsonl`: a header line, then one line per vector,
   functions in name order, vectors in draw order (format below).

Each function's stream starts at `streamOf seed name` (the seed mixed with
FNV-1a of the function's name), so adding a function does not change another
function's vectors.

## Input generation

Draws, by type. All come from the stream, in a fixed order.

| Type | Draw |
|---|---|
| `Nat` | 40%: below 16; 25%: below 2^16; 20%: a bounds edge on purpose (0, 1, `2^32 ± 1`, `2^53 ± 1`, `2^63`, `2^64 - 1`, `2^64`, and neighbours); 15%: uniform below 2^64 |
| `Int` | a `Nat` draw, negated half the time (so the bounds above occur negated too) |
| `Bool` | a fair coin |
| `UIntN` (8–64) | a quarter below 16, a quarter a bounds edge that fits (`0`, `1`, `max - 1`, `max`, and the `Nat` edges up to `max`), a half uniform over the range |
| `Int8`..`Int64` | a quarter small (within ±16), a quarter bounds and their neighbours (min, min+1, max-1, max), a half uniform over the range (two's complement of the low N bits) |
| `Char` | a quarter each: ASCII; the BMP below the surrogates (Latin-1 and beyond); the astral range (emoji, 4 bytes); and one of the boundary scalar values (0, `0x7F`, `0xD7FF`, `0xE000`, `0x10FFFF`). Never a surrogate (Lean has no such `Char`) |
| `Float` | a third each: a special (`±0.0`, `±1.0`, `±0.5`, `±Inf`, NaN, `±max`, the least subnormal, `±min` normal); a finite draw (a `Nat` scaled by a power of two, signed); or uniform random bits through `Float.ofBits`, which gives every bit pattern. Every NaN an argument draw gives is Lean's canonical NaN (`0x7ff8000000000000`), the bits the decoders produce |
| `String` | 0–12 code points from a fixed alphabet: letters, digits, space, the JSON escapes (`"`, `\`, tab, newline), `é`, `ß`, `日`, `😀`, DEL, U+0001 |
| `List α`, `Array α` | length 0–8; one time in eight, 0–24 |
| `Option α` | `none` one time in four |
| enum `E` | a uniform choice among its constructors |
| structure `S` | each field drawn in declaration order; a type with invariants: see Preconditions |
| union `U` | a uniform choice among its constructors, then each of its fields in order (a constructor's fields are drawn by the same rules as a structure's) |

The `Float` special values are drawn deliberately because the codec format
pins them (the replay runs on the host's platform: the bits of a NaN a function
*computes* are the platform's, and Lean's `encodeJson` writes them as they are;
this is not verified on x86, where the default NaN has its sign bit set): `-0.0` keeps its sign, `±Inf` and subnormals keep their bits, and a
NaN is Lean's one canonical NaN (`0x7ff8000000000000`), which the decoders
canonicalise too. So a replay tests the bits, not only the numbers.

### The draw version

The header carries `"dist"`: the version of the draws above. **Changing any
draw bumps `dist`** (the sequence of values a seed gives changes, so every
host's file changes). Adding a generator for a type that had none does not
change any existing draw, so it does not bump `dist`; the slice-2 types are
new, and `dist` stayed 1 for them. `dist` is 2 since the `Nat`/`Int`/`UIntN`
bounds bucket above: a uniform draw essentially never lands on `2^53 + 1`,
so the edges are drawn on purpose, and every seeded file changes. A replay
test refuses a file whose `dist` it does
not know (below).

## Preconditions

Two sources of a precondition.

- **Type invariants (built).** A structure proof field (`IR.Invariant`, a
  `Prop` field such as `pos : n > 0`). The vector program states each
  invariant's check as `def «check T.f» (args…) : Bool := decide (prop)`, with
  the proposition as Lean prints it (`Invariant.prop`) and the binders typed
  from the fields. Why not the lowering's own `T.<field>_ok`: those are added
  to leanto's in-process environment (`Leanto/Lower/Basic.lean`, `ctorChecks`),
  not to the compiled module the program imports. The proposition was decided
  by the lowering, so if it does not elaborate and decide here too, the
  program fails to compile and nothing is written. (A check that Lean
  re-elaborates from text is a weaker link than the decoder's own check; the
  TypeScript replay is what confirms the two agree.)
  The generator draws the data fields, tests every check, and builds the
  structure with named arguments, the proof fields as `of_decide_eq_true h`.
  Failed draws retry: up to **100** tries per value; if none satisfies the
  checks, the function is refused at run time with that reason
  (`Leanto.Vectors.refused`), at that draw (the predicate is rarely true). Scope:
  - A type with an invariant is generated only as a **top-level** parameter
    or result of an exported function. As a field of another type, or inside
    a `List`/`Array`/`Option`, it is refused ("a type with an invariant inside
    another type is not generated yet"): its generator returns `Option`, and
    composing that is a later step.
  - An invariant whose check reads a field that is itself a subtype or a
    dependent `Fin` (`Cursor`'s `pos : Fin len`, `Evens`'s `e`) is refused when
    the IR shows it; a dependent bound the IR does not show (a plain-typed
    field) makes the Lean program fail to compile, and nothing is written.
    That loud failure is the known gap.
  - A check whose `FnDecl`/Invariant is an error (the predicate is not
    decidable) refuses the type, with the error text.
- **Function hypotheses and subtype parameters (still refused).**
  `FnDecl.requires` lists the hypotheses (`h : i < xs.size`) and refined
  parameters (`{x // p x}`) of a signature. The IR gives their text, not a
  decision procedure, so a draw cannot be filtered by them. Refused with that
  reason. (A decidable hypothesis could be built the same way, by a check
  function of the same shape; not in this slice.)

## The vector format

The first line is the header; each later line is one vector:

```json
{"leanto_vectors":1,"dist":2,"module":"Examples.Cart","seed":1,"count":200}
{"fn":"Examples.Cart.subtotal","args":[[{"sku":"a","unitCents":"250","qty":"3"}]],"result":"750"}
```

- Header: `leanto_vectors` is the file format's version (1), `dist` the draw
  version (2), `module` the module, `seed` and `count` what was asked for.
  The header has no expected value.
- Vector: `fn` the Lean name; `args` one JSON value per parameter, in order;
  `result` the result. Values are in `encodeJson`'s format (`Nat`/`Int`/`UIntN`/
  `IntN` decimal strings, `Char` a one-character string, `Float` `"0x"` and 16
  hex digits of its bits, structures objects with Lean's field names, enums
  constructor names, `Option` `null` or the value, unions `{"tag": ctor, ...}`).
- One object per line, `\n`-terminated. No other lines.

Refusals printed at run time are not in the file.

## The TypeScript replay test

The `--out` directory's `<Module>.test.ts`, written by leanto (not edited by
hand), run by node's
built-in test runner (`node --test`), with type stripping (Node 22.18 or 23.6
and later; the container runs Node 24).

- It reads the vector file next to itself. First it checks the header:
  `leanto_vectors` must be 1 and `dist` must be 2, the versions this test
  was generated for. Otherwise it fails with "regenerate: `leanto vectors`
  writes dist N, this test replays dist 2" (and the same for the file format).
- It imports `rt`, each function from its module, and each codec it needs
  (`TSCodec.codecOf`, the codec expressions the generated code uses).
- Per function, one `test`: for every vector, each argument decodes with its
  codec and encodes back to the same JSON; the generated function is called;
  `ret.encode(result)` deep-equals Lean's result (`assert.deepStrictEqual`,
  the message names the function, the index and the line).
- A vector for a function the test does not replay fails.

The file type-checks under the strict settings of `tests/ts/tsconfig.json`.

## Refusals

A function is refused, with a reason, if any of:

- it has type parameters, hypotheses or refined parameters (`requires`), or
  returns a function (`curried`);
- a parameter or result has a type outside the slice (below);
- a type it names is refused: a generic type; a recursive type (its generator
  would not terminate), for a structure or a union; a refined field (`Fin`,
  `Vector`, a subtype) inside a type; a union with a constructor invariant (a
  proof field); a type with an invariant used other than at top level; or an
  invariant that is not decidable.

Still refused, by name: `Unit`, `Except`, pairs, `Std.HashMap`, `Std.HashSet`, `Std.TreeMap`,
`Std.TreeSet`, `Vector`, `Nat53`/`Int53`, functions, and string buffers. Each
is a later slice with its generator and its codec check.

## What is left out

- Other languages' replay tests (Ruby, Python, Java, Go, Rust): the file
  format is ready; each runner is a later step.
- Generics, recursive types, invariants inside other types, function
  hypotheses and subtype parameters (refused, not skipped).
- Shrinking and coverage guidance.
- Host-side errors and effects: a function's panic returns Lean's default on
  both sides and is compared as such; exceptions in host code are not vectors.
- Timeouts: a function that does not terminate on a draw makes the command
  hang. Accepted for now.
- Float functions whose libm results differ between C and JavaScript (`sin`,
  `exp`, …) can disagree in the replay; a real divergence to report, not a
  generator issue. Not separated out.

## Decisions and alternatives

- **Generator in leanto, not Plausible.** Plausible would add a dependency
  and a second source of randomness whose sequence can change across
  releases. A small SplitMix64 with a fixed draw order does not.
- **Generate from the IR, not from Lean's `Expr`.** The IR has the types the
  codecs use and the refinements they check, so the vectors and the generated
  codecs agree on what a value is. The Lean side builds the values with Lean's
  own constructors and computes results with Lean's own functions.
- **Refuse, do not skip, by default.** A skip would quietly shrink the checked
  surface; `--skip-refused` is an explicit, failing-by-default choice.
- **Preconditions by rejection, using Lean's own check.** The check functions
  are the lowering's, so the draw is filtered by exactly the predicate the
  decoders check, and the proof comes from that same decision.
- **`--check` regenerates in memory.** Same comparison as regenerating in a
  temporary directory, with nothing to clean up.
- **One file per module, one JSON line per vector, a header line.** The header
  is what a version check and `--check` need.
- **Expected values are never typed.** The only expected values are `result`,
  from Lean.

## Verification plan

- `tests/conformance/run.sh` (lane `ts`) on `Examples.Cart`: the vectors are
  identical across runs; the replay passes; a negative control (one expected
  value changed in a copy) fails; `--check` passes on the committed-style
  output and fails on a copy with a changed header `dist` and a changed line.
- Refusal and skip: `Examples.Money` (`--skip-refused` prints each skipped
  function and exits 1; with `--allow-partial` exits 0 and writes the rest),
  and a refusal without `--skip-refused` writes nothing.
- Slice 2 types: `Fixtures.Refined` (`Pos`, `Range` as top-level parameters:
  invariant preconditions, and a refusal when nested) and `Examples.Money`'s
  `Int64`/`Char`/`Float` functions replayed by node (`Float` specials included).
- `bin/gen-diff fcb96b9ad`: byte-identical.
