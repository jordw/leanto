#!/usr/bin/env bash
# Proofs, then the generated Rust compiled without warnings and compared with Lean's own answers.
set -euo pipefail
cd "$(dirname "$0")/../.."
# (in the dev image: tests/lanes/<lane>.sh, or bin/dev bash Small/rust/check.sh)
dev() { (cd dev && "$@"); }
out=.lake/rust-new
if [ -z "${SMALL_BUILT:-}" ]; then  # (lane build has built it)
  rm -rf $out/src; mkdir -p $out/src
  rm -f dev/.lake/build/lib/lean/Small/ShowRust.{trace,olean}  # so that it writes its files again
  dev lake build Proofs Leanto.Small.RustOps Small.ShowRust > $out/build.log 2>&1 || { grep -A5 error $out/build.log; exit 1; }
fi
cp Leanto/Small/rust/{rt,num}.rs Small/rust/check.rs $out/src/
cp Small/rust/Cargo.toml Small/rust/Cargo.lock $out/
# the numbers are the ones that Leanto/Runtime/Rust.lean transcribes
"$(command -v python3 || command -v python)" - <<'PY'
import re
old = open("runtime/rs/rt.rs").read().replace('#[cfg(feature = "bigint")]\n', "")
new = open("Leanto/Small/rust/num.rs").read()
new = new[new.index("/// Lean's `Nat`"):]
for part in re.split(r"\n\n(?=\S)", new):
    assert part.strip() in old, "not in runtime/rs/rt.rs:\n" + part
PY
{ echo 'mod num;'; echo 'pub mod rt;'
  for f in $out/src/*.rs; do b=$(basename $f .rs); case $b in num|rt|check|lib) ;; *) echo "pub mod $b;" ;; esac; done; } > $out/src/lib.rs
dev lake env lean --run ../Small/Vectors.lean > $out/ops.json || { head -c 2000 $out/ops.json; exit 1; }
dev lake env lean --run ../Small/SampleVectors.lean > $out/samples.json || { head -c 2000 $out/samples.json; exit 1; }
# clippy would rather have `map` for `if let Some`, `?` for `let … else`, ranges for two comparisons, and names for long types;
# it takes a Nat's `a - 1`, which stops at 0, for a machine number's (int_plus_one)
bash -c "cd $out && cargo clippy -q --locked --color never --lib -- -D warnings -A clippy::manual_map -A clippy::question_mark \
  -A clippy::manual_range_contains -A clippy::type_complexity -A clippy::int_plus_one && cargo run -q --release --locked --bin check ."
