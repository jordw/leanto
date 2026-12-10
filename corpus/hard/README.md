# The hard corpus (corpus/hard/)

Larger authored Lean programs in business-logic shapes, measured next to
VERINA and never mixed into it. The design, the program groups and the
decisions are in [proposals/hard-corpus.md](../../proposals/hard-corpus.md).

## Layout

- `CorpusHard/<Domain>/<Module>.lean`: the program modules (Lean library
  `CorpusHard`, dev/lakefile.toml). Only `@[leanto]` entry points are
  exported; a refused module is kept apart from the rest of its program.
- `programs.json`: the programs, their modules, refused modules and entry
  points. `manifest.mjs` writes `manifest.json` (one task per entry).
- `vectors/<Program>.lean`: Lean's expected values for each program's
  entries (`Corpus.case`), one JSON object keyed by entry name. Written
  by hand for the inputs; every expected value is Lean's own output.
- `vectors/<id>.json`: computed by the runner from the committed
  `vectors/<Program>.lean` programs at run time, not committed (like
  `tests/vectors/*.json`). `results.json`, `REPORT.md`, `rootcauses.json`:
  written by the runner, the report and the author (see below).

## Commands

    node corpus/hard/manifest.mjs                     # manifest.json from programs.json
    bin/dev --dev lake build CorpusHard               # build the modules (refused ones fail: expected)
    bin/corpus --set hard                             # the whole pipeline (build, run, eval, report)
    bin/dev node corpus/run.mjs --set hard --jobs 2 --no-cache   # measure only
    bin/dev node corpus/report.mjs --set hard         # REPORT.md from results.json

`--no-cache` is needed after a change to the runner: its verdict cache is
keyed on the tree and the job, not on the runner's code.

## Run time

The machine this was run on has 2 CPUs. Each task type-checks its module in
six languages, so one task takes 30-170 s. With `--jobs 2`, the full run of
221 tasks took 4886 s (about 81 minutes, `--no-cache`); the Python checks of
the Abac and Expr modules account for most of the long tasks (they time out).
The evaluator (`corpus/eval.mjs --set hard`) took about 8 minutes.

## Refused modules

Five modules are refused by leanto (their Lean build fails with a located
refusal); their entries are measured as `not lowered`. The refusal text is
in each module's build log, not in dump-ir's output (dump-ir reports the
missing object file, see rootcauses.json).
