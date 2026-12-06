---
section: Changed
---
- `bin/corpus` is incremental: each result (Lean's vectors, `dump-ir`/`gen`,
  each language's verdict) is cached in `.lake/corpus-cache` under a hash of
  everything that decides it, so a docs-only rerun takes seconds and a
  one-backend change reruns only that language. `--no-cache` measures
  everything; `--shard I/N` and `--merge` split the run across CI jobs
  (slow.yml runs 4 shards). See corpus/README.md, "Cache, shards".
