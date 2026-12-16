# Python perf baseline (before Python mirrors the IR)

`bin/test --perf --no-build-checks` on origin/main 50aff2c8 (a git worktree,
2026-12-16, aarch64, 2 cores), kept for the before/after comparison of branch
`proofs-e2e-python` (docs/costs.md). `py.tsv` and `lean.tsv`: seconds per call,
`bench<TAB>n<TAB>seconds` (tests/py/perf.py, tests/perf/Perf.lean);
`compare.txt`: tests/perf/compare.py's table for every language;
`versions-py.tsv`: tests/py/versions.py.

Caveat: other jobs (Lean builds, pyright) ran on the same machine during part
of this run, so these numbers are noisy; the after-comparison reruns both trees
back to back.
