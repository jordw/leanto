# Differential fuzzing against Lean

`bin/fuzz` checks the generated code of every language against Lean on random
inputs. Lean generates the inputs and computes every expected output; no
expected value is written by hand.

```sh
bin/fuzz                                  # 400 cases from a random seed, every language
bin/fuzz --seed 7 --count 2000 --lang ts,rs
bin/fuzz --time 600                       # new seeds until 10 minutes have passed
bin/fuzz --kinds bad,deep                 # only some kinds of case (below)
bin/fuzz --case str:1039343067777871686:0 --lang ts   # replay one case (a repro line)
```

It prints the seed, how many cases each language got right, and for every
divergence the case shrunk to its smallest size, Lean's output, the
language's, the fields that differ, and a one-line repro. `.lake/fuzz/`
keeps the cases (`cases.jsonl`) and every failure (`failures.jsonl`). Exit
status 1 means a divergence not listed in `expected.tsv`.

## How it works

1. **Probes** (`Fixtures/Fuzz.lean`, part of `Fixtures`, so generated into
   `tests/<lang>/gen` and checked by `bin/test` like every fixture): each
   takes one value and returns one, both of types with JSON codecs. They
   cover `Nat`/`Int` arithmetic around 2^31/32/53/63/64/128 (and negative,
   and huge), `UInt8/16/32/64` wrapping and shifts, `Int` division variants,
   nested `Option`/`Except`, `Char` and `String` with 1- to 4-byte UTF-8 and
   astral characters, `String.Pos` at every byte offset (through
   `Fixtures.StrPos`), `Fixtures.Strs` and `Fixtures.Cases`, `List`/`Array`
   operations at boundary indices, `HashMap`/`HashSet` with structure and
   pair keys, updates of values also held elsewhere (`aliasProbe`: arrays,
   lists, strings and maps kept in lists, captured by closures, appended to
   themselves), and the codecs (`echoRec`: every kind of field;
   `echoTree`/`treeSummary`: recursive types, deeply nested).
2. **Generator** (`Gen.lean`, run with `lean --run`): a splitmix64 stream
   seeded from `--seed` and the case's index gives each case a *kind*, a
   *case seed* and a *size* (0 to `--max-size`, cycling). Values are biased
   to edges: powers of two ±2, widths' limits, empty and one-element
   collections, indexes at, just past and far past the end, every UTF-8
   length, combining marks, U+FEFF, U+2028, U+10FFFF. Lean runs the probe
   (`Fixtures.Fuzz.*`, the very functions leanto translates) and encodes
   input and output with `Leanto.EncodeJson`. A case is a function of its id
   `kind:caseSeed:size` alone.
3. **Malformed JSON** (kind `bad`): a random `Rec`'s encoding is broken or
   respelled (whitespace, field order, unknown fields holding huge numbers,
   deep nesting or lone surrogates, duplicate keys, numbers as JSON numbers
   or as `"007"`, `"-0"`, `"256"` for a `UInt8`…, missing fields, wrong
   types, string escapes, truncation, trailing garbage, single quotes, the
   special forms of `Option (Option _)`, `Option Unit`, `Except`, pairs,
   maps, sets, `Char`, enums and unions). Lean's reference decoder in
   `Gen.lean` judges it: `Lean.Json.parse` (RFC 8259; it rejects duplicate
   object keys) then the rules of docs/design.md §3.5, plus a check for lone
   surrogate escapes. Each language must give the same verdict, and the same
   output when it accepts; a `DecodeError` is the only acceptable rejection.
   Kind `deep` feeds trees 200 to ~5000 levels deep: a `DecodeError` is
   acceptable there, and so is the runtime's named "leanto: recursion too
   deep in <function>" error (recursion is emitted plainly; a call deeper
   than the host stack raises it: docs/limitations.md, "Recursion depth").
   Any other crash, a hang or a wrong output is not.
4. **Drivers** (`tests/ts/fuzz.ts`, `tests/rb/fuzz.rb`, `tests/py/fuzz.py`,
   `tests/java/Fuzz.java`, `tests/go/fuzz/main.go`, `tests/rs/fuzz.rs`):
   read `{id, probe, input}` lines with the generated `FuzzCase` codec,
   decode the input with the probe's generated codec, call the generated
   probe, encode its output, and print `{id, kind, text}` with `kind` one of
   `ok`, `reject` (a `DecodeError`) or `crash` (anything else; `decoding: `
   when it happened while decoding). A driver that dies (a stack overflow
   aborts Rust and Go) is charged with the case it was on and restarted on
   the rest. So is one that hangs: a driver that prints no result for
   `--case-timeout` seconds (default 30; each driver flushes one line per
   case) is killed with everything it started, and its case is reported as
   a `hang` with its language, seed and repro line. A hang fails the run
   and is not shrunk. `tests/fuzz/watchdog_test.py` checks this with a fake
   driver, first thing in lane fuzz.
5. **Comparing and shrinking** (`fuzz.py`): `ok` cases must match Lean's
   text exactly; `reject` cases must be rejected. Failures are grouped by
   language and category (kind and probe, or for `bad` the mutation); the
   first few of each are shrunk: the same kind and case seed at every
   smaller size, keeping the smallest that fails the same way.

## Known divergences: `expected.tsv`

`language<TAB>category prefix<TAB>audit id` per line (`*` for every
language). A failure whose category starts with the prefix is reported as
expected and does not fail the run, so a known open bug never hides a new
one in the same run, and its probe stays in place. Remove the line when the
bug is fixed (audit/fuzz/REPORT.md lists them all).

## Where it runs

- `bin/test`: a fixed seed, a few hundred cases, every language (under a
  minute), after the language suites, on the code they just checked.
- `.github/workflows/slow.yml` (job fuzz): nightly, a random seed, about 40 minutes.
- By hand: `bin/fuzz --time …` after touching a backend or a runtime.
  `bin/fuzz` first regenerates `tests/<lang>/gen` (`bin/gen core`), so it
  always runs the current backends.

To add a probe: a `@[leanto]` function from one codec type to another in
`Fixtures/Fuzz.lean`, a kind in `Gen.lean` (`kinds`, `genCase`), and one line
in each driver.
