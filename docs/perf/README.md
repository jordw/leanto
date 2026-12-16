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
- `rb-proofs-e2e-ruby-ed1cec5a.run{1,2,3}.tsv`: Ruby on the generated Fixtures of
  branch proofs-e2e-ruby ed1cec5a (lists are cons cells, options tagged, inside
  generated code), three runs (the first from `bin/test --perf`, two back to
  back), same machine and image, 2026-12-16, nothing else running;
  `lean-ed1cec5a.tsv`: Lean's timings from the same `bin/test --perf`.
- `rb-ratios-ed1cec5a.tsv`: per benchmark, the median of the three new runs over
  the median of the two main-50aff2c8 runs at each size, as a geometric mean
  over the sizes and at the largest; the spreads are the largest max/min
  ratio between runs of one tree at one size (a ratio within them is noise).
  Over all benchmarks: 1.54. Worst five: listGet 16.3, posFindStr 10.0,
  posFresh 4.7, forLet 3.8, runEffects 3.5. consShared 0.29 and prependLoop
  0.68 (both linear now, as Lean).
- `rb-proofs-e2e-ruby-2ea3c971.run{1,2}.tsv` and `rb-main-50aff2c8.same-host.run{1,2}.tsv`:
  branch proofs-e2e-ruby 2ea3c971 (`nat_sub` of locals written in place) and
  origin/main 50aff2c8 (lists as arrays), regenerated and timed on one host,
  alternating branch, main, branch, main (`ruby tests/rb/perf.rb`, dev image,
  2 cores, aarch64, 2026-12-16). This host is about 1.6x faster than the one
  of the runs above, so only ratios within one host compare. Median of the
  two runs per size, geometric mean over sizes: over all 58 benchmarks 1.44;
  listGet 13.5 (14.2 at 16000), posFindStr 8.0 (5.6 at 16000), posFresh 4.0,
  runEffects 3.9, revFlat 3.5.
