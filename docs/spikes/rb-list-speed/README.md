# Ruby list speed: measurement scripts (2026-12-16, branch proofs-e2e-ruby)

Scratch scripts kept for the next session; paths inside point at the dev
container's /work mount.

- `lg2.rb`: listGet split into a fixed cost per lookup and a cost per cell walked
  (fit: 660 ns + 102 ns/cell, no YJIT), and one cell's cost built up op by op.
- `alloc.rb`, `some.rb`: allocation cost of `Rt::Some` (Data.define, ~575 ns net)
  against plain classes; `some.rb` times a frozen plain class that keeps both
  `Some.new(v)` and `Some.new(value: v)` (~506 vs 649 ns, measured under load).
- `pfs.rb`: posFindStr split into its calls (allocating cons cells ~76%).
- Lost with the scratch directory: the scripts that built another commit in a
  worktree and timed both trees alternately, and the unlinked-primitives lister.
