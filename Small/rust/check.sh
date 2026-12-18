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
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/ops.json $out/ops.json; else dev lake env lean --run ../Small/Vectors.lean > $out/ops.json; fi; } || { head -c 2000 $out/ops.json; exit 1; }
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/samples.json $out/samples.json; else dev lake env lean --run ../Small/SampleVectors.lean > $out/samples.json; fi; } || { head -c 2000 $out/samples.json; exit 1; }
# the generated modules allow the clippy lints they knowingly break (Leanto/Small/RustPrint.lean)
bash -c "cd $out && cargo clippy -q --locked --color never --lib -- -D warnings && cargo run -q --release --locked --bin check ."
