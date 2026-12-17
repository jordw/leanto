# corpus/: measuring leanto on existing Lean programs

> Historical material from the retired compiler's measurement campaign.
> It is not built by `bin/test`, nothing in it is authoritative, and
> the supported compiler is `Leanto/Small/` (see `../CONTRIBUTING.md`).

A corpus of small Lean 4 programs written by others, used to measure how much
real Lean leanto lowers, and whether the generated TypeScript, Ruby, Python,
Java, Go and Rust reproduce Lean's results and pass the checkers bin/test runs
(tsc strict, ruby -wc, pyright --strict, javac -Xlint:all -Werror,
gofmt/go vet/staticcheck, cargo clippy -D warnings; a checker failure counts
as a failure, kind `check`). Results: [REPORT.md](REPORT.md) (generated) and
[results.json](results.json). Run with `bin/corpus` (not part of `bin/test`;
reruns reuse unchanged results, see Cache).

## Source

**VERINA** (Verifiable Code Generation Arena), Ye et al. 2025,
<https://github.com/sunblaze-ucb/verina>, commit
`66b3ce5014edafb20cb26b87c681e7f31847249f` (2026-08-16), directory
`datasets/verina/`. **License: Apache-2.0** (upstream/LICENSE).

Why VERINA: 189 tasks (verina_basic_1…108, verina_advanced_1…81), each with a
reference implementation in Lean 4 (not only a spec), a signature in
task.json and test inputs in test.json; Apache-2.0 allows vendoring. Its
functions are typical small programs (lists, arrays, integers, strings,
`Id.run do` loops, `HashMap`), ported from Dafny benchmarks, LeetCode and
HumanEval-style problems. The alternatives were worse fits: CLEVER (HumanEval
in Lean) ships specs and few reference implementations; FVAPPS mostly has
`sorry` bodies; no other set of Lean 4 programs had tests and a license.

VERINA targets Lean v4.18 with Mathlib imported; leanto pins v4.36.0 and has
no Mathlib. In practice the *implementations* barely use Mathlib (only
specs and proofs do), so few tasks were lost to it.

## Layout

- `upstream/<id>/{task.lean,task.json,test.json}`, `upstream/LICENSE`: the
  upstream files, unmodified.
- `vendor.mjs`: the mechanical transformation below (`bin/dev node
  corpus/vendor.mjs`); writes `Corpus/Verina/<id>.lean`,
  `vectors/<id>.lean` and `manifest.json` (per task: status, what was
  stripped, build error if excluded).
- `Corpus/Verina/<id>.lean`: module `Corpus.Verina.<id>`, in the Lean library
  `Corpus` of the dev package (dev/lakefile.toml, `srcDir = "../corpus"`).
  Not a default target and not imported by `Examples.lean`, so `lake build`,
  `bin/test` and the snapshots are unaffected. `bin/dev --dev lake build
  Corpus` builds it.
- `Corpus/Enc.lean`: JSON encoding of arguments and results (docs/design.md §3.5).
- `vectors/<id>.lean` → `vectors/<id>.json`: Lean's own results on every
  test.json input (`{"args", "result"}` per case), like tests/vectors. The
  `.json` is computed by `bin/corpus` at run time and not committed (the
  `.lean` is the committed input, as in `tests/vectors/`).
- `harness/`: one harness per language. Each finds the generated function by
  its `Lean: `name`` doc comment, builds the arguments from JSON by their IR
  type (from `dump-ir`), calls it, and encodes the result. Types covered: the
  ones the corpus's lowered functions use (`Nat`, `Int`, `UIntN`, `Bool`,
  `String`, `List`, `Array`, `Option`, `Prod`); a function with any other
  type is skipped and counted, never guessed.
- `run.mjs` (per function: vectors, `dump-ir`, then `gen` + harness for each
  language) → `results.json`; `report.mjs` → `REPORT.md`.
- `cache.mjs`: the cache below.

## Cache, shards

A rerun only measures what changed. Each step's result is stored in
`.lake/corpus-cache/` (`--cache DIR` or `LEANTO_CORPUS_CACHE` to move it)
under the SHA-256 of everything that decides it, and reused only when that
hash is the same:

| step | its key covers |
|---|---|
| Lean's results (`vec/`) | the vectors file and the source of every repository module it imports, transitively |
| `dump-ir`, `gen` (`gen/`) | the leanto executable's bytes (everything compiled in, the runtimes too), `runtime/`, the task's module and its imports |
| one language's verdict (`verdict/`) | every file `gen` wrote for it, the job (function, IR signature, Lean's cases), the harnesses, the checker configs (`tests/ts`, `tests/py`, `tests/rs`), the tool versions in the dev image |

Every key also covers `run.mjs`, `cache.mjs`, the toolchain, the lakefiles
and manifests, `docker/` and the machine architecture; editing the runner
reruns everything. A result where a command timed out is never stored (it
depends on load), and a task with an import the cache can't resolve to a file
is not cached. So a docs-only change reruns nothing, a change to one backend
regenerates every task (gen is ~1 s a language) but reruns only the verdicts
whose generated code changed, and a change to lowering reruns what it
changed. `bin/corpus --no-cache` measures everything again (and refreshes
the cache); it gives the same results.json, timings aside.

`bin/corpus --shard I/N` measures shard I of N (tasks split by their times
in the committed results.json, so every shard computes the same split) into
`.lake/corpus-shards/I-of-N.json`; `bin/corpus --merge FILE...` checks that
the N files cover every task once and writes results.json and REPORT.md as
one run would (`seconds` is the slowest shard's). `.github/workflows/slow.yml`
runs 4 shards in parallel jobs, each with its own `actions/cache` of the
corpus cache, and merges them. `LEANTO_CORPUS_RW=1 bin/corpus` also fetches
and sends the cache through the rw file store (`corpus-cache/`), for agents
on the same template; entries are content-addressed, so sharing them is safe.

## What was changed, mechanically (vendor.mjs)

For every task:
1. Everything from `-- !benchmark @start postcond_aux` to the end of the file
   is dropped: the postcondition, its helpers, the correctness theorem and its
   proof (these are what need Mathlib; leanto erases specs and proofs anyway).
2. `import Mathlib…` lines are dropped (19 tasks had them) and
   `import Leanto.Attr` is added.
3. `attribute [leanto] <name>` is appended for the implementation (the
   function named in task.json's signature). Helpers are not tagged: leanto
   reaches them as dependencies, as it would in a user's code.
4. If the result does not build, the precondition's body (and its
   `precond_aux` helpers) is replaced by `True` and the build retried. This
   was needed for 1 task (verina_advanced_10, whose precondition uses
   `Nat.Prime` from Mathlib). Preconditions are `Prop` arguments that leanto
   erases, so this does not change the code measured.
5. If it still does not build, the task is **excluded**. 19 tasks were, all for
   Lean API drift between v4.18 and v4.36 (not Mathlib):
   `Array.mkArray` removed (10), `String.data` (6), `Std.HashSet.empty` (2),
   `String.Iterator` field notation (1), and one where `simp` hits the
   recursion limit while elaborating the code (verina_basic_86). Their errors
   are in manifest.json and REPORT.md. They were not rewritten.

Nothing else was edited: no implementation was changed to suit leanto.
The vectors render each test input the way VERINA's own test generator does
(`render_unit_test_value` in `src/verina/dataset/template.py`) and pass
`(by sorry)` for the precondition, as VERINA's `#guard` tests do.

Result: **170 of 189 tasks vendored** (169 unchanged apart from steps 1-3, 1
with its precondition stripped).

## Through the evaluator (`corpus/eval.mjs`)

A second, separate measurement: the same vectors run through the Core IR
evaluator (proposals/ir-eval.md; `tests/ir/Corpus.lean`), with no generated
code. It is a documented command, not a `bin/test` lane (it takes about 3.5
minutes on this 2-core machine, most of it one process per task):

    bin/dev --dev lake build leanto-corpus-eval Corpus
    bin/dev --dev node corpus/eval.mjs            # --only id,id for some tasks

For each task it lowers `Corpus.Verina.<id>` (as `dump-ir` does), decodes each
case's JSON arguments by the IR parameter types with the encoding of
`Corpus/Enc.lean`, runs the function in the evaluator, encodes the result the
same way and compares the two JSON values with Lean's. Each disagreement is
printed with its repro (task, function, arguments, Lean's JSON, the
evaluator's): a lowering-bug candidate. The exit status is 1 if any case
disagreed or failed.

The result at the time of writing (170 vendored tasks, 981 cases):

| agree | disagree | failed | refused | not run |
|---:|---:|---:|---:|---:|
| 963 | 0 | 0 | 0 | 18 |

The 18 cases not run are in six tasks, each with its reason:

- three tasks that leanto refuses to lower, because they call
  `Std.HashMap.toList` or `Std.HashSet.toList` (the lowering's located error;
  `verina_advanced_35`, `verina_advanced_55`, `verina_basic_22`);
- three tasks with no Lean results, because their vector programs do not
  compile: `verina_advanced_10` (a float literal at `Nat`), `verina_basic_70`
  (a predicate argument, `Int → Bool`, with no `Enc`), `verina_basic_104` (a
  `Map` argument with no `Enc`). These are limits of the vectors, not of the
  evaluator; `results.json` records the errors.

The remaining 19 tasks of the vendoring are excluded (see above), so they have
no module to run.

## The hard set (`--set hard`)

`corpus/hard/` is a second, separate set: larger authored programs in
business-logic shapes, measured next to VERINA, never mixed into it. Its
design, layout and per-program groups are in proposals/hard-corpus.md; its
command and results are in corpus/hard/README.md. `bin/corpus --set hard`
runs it; `node corpus/run.mjs --set hard` runs the measurement alone.

