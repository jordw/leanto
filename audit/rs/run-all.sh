#!/bin/sh
# Every repro of audit/rs/REPORT.md, from the repository root:
#   bin/dev sh audit/rs/run-all.sh
# 1. differential probes (Probe/*.lean): Lean's `report` vs the generated
#    crate's `report()` (run.sh); 2. host programs (host/src/bin/*.rs) calling
#    generated crates; 3. rw/rustic-crow's string positions (pos/run.sh).
set -u
cd "$(dirname "$0")"
export CARGO_TARGET_DIR=/work/.lake/rs-target
echo "#### 1. differential probes (expected: agree, except where REPORT.md says)"
for m in Num Str Names Clash Eq Generic Own Own2 Rec Fuzz StrConv Conv Bounded Vis Shape ExcFold Pre \
         ULit Odd Modify Mods LoopRec; do
  echo "### $m"; sh run.sh "$m" 2>&1 | grep -E "agree|^[<>]|^error|overflowed|-->" | head -8
done
for f in chainCase sumCase chainSmall evenSmall spineCase evenCase dropCase eqCase; do
  echo "### Deep $f"; sh run.sh Deep "$f" 2>&1 | grep -E "agree|^[<>]|overflowed" | head -3
done
echo "#### 2. host programs"
for m in Perf BoxClone; do
  low="$(echo "$m" | tr '[:upper:]' '[:lower:]')"
  lake build -q "Probe.$m" >/dev/null 2>&1; rm -rf "gen/$low"
  lake exe leanto gen "Probe.$m" --to rs --out "gen/$low" > /dev/null
done
(cd host && cargo build -q --offline --release 2>&1 | head -5)
b=/work/.lake/rs-target/release
echo "### perf (ratio ~2 linear, ~4 quadratic)"; $b/perf 20000
echo "### box_clone"; $b/box_clone 5000
echo "### json_depth 100000 (main thread)"; $b/json_depth 100000 2>&1 | tail -2
echo "### json_depth 10000 thread (2 MiB)"; $b/json_depth 10000 thread 2>&1 | tail -2
echo "### drop_depth 1000000"; $b/drop_depth 1000000 2>&1 | tail -2
echo "### bounded (release)"; for a in big add addi neg; do $b/bounded $a; done
echo "### derived_traits"; $b/derived_traits
echo "### send_sync"; $b/send_sync
echo "### nat_digits"; $b/nat_digits
echo "### Lean timings for comparison"
lake env lean --run lean/PerfLean.lean 20000
lake env lean --run lean/BoxLean.lean 5000
echo "#### 3. rw/rustic-crow string positions"
sh pos/run.sh
(cd pos && cargo build -q --offline --release 2>&1 | head -3)
for w in find rev str; do $b/find_mid $w 2>&1 | head -2; done
