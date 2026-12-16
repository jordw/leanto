# Saved perf runs

Timings of the scaling benchmarks (tests/perf/benches.tsv), kept so that a
later change can be compared with them on the same kind of machine.
`bench<TAB>n<TAB>seconds per call`, as `bin/test --perf` writes them.

- `rb-main-50aff2c8.run{1,2}.tsv`: Ruby (`ruby tests/rb/perf.rb`) on the
  generated Fixtures of origin/main 50aff2c8, two runs back to back, before
  generated Ruby mirrored the IR (branch proofs-e2e-ruby). 2 cores, aarch64,
  in the dev image, 2026-12-16.
- `lean-50aff2c8.tsv`: Lean's own timings of the same benchmarks
  (tests/perf/Perf.lean), same machine, between the two Ruby runs.
