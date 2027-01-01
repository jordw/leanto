#!/usr/bin/env bash
# Proofs, then the generated Rust compiled without warnings and compared with Lean's own answers.
set -euo pipefail
cd "$(dirname "$0")/../../../.."
# (in the dev image: tests/lanes/<lane>.sh, or bin/dev bash tests/fixtures/small/rust/check.sh)
dev() { (cd dev && "$@"); }
out=.lake/rust-new
if [ -z "${SMALL_BUILT:-}" ]; then  # (lane build has built it)
  rm -rf $out/src; mkdir -p $out/src
  rm -f dev/.lake/build/lib/lean/tests/fixtures/small/ShowRust.{trace,olean}  # so that it writes its files again
  dev lake build Proofs Leanto.Backend.Rust.RustOps tests.fixtures.small.ShowRust > $out/build.log 2>&1 || { grep -A5 error $out/build.log; exit 1; }
fi
cp Leanto/Backend/Rust/{rt,num}.rs tests/fixtures/small/rust/check.rs $out/src/
cp tests/fixtures/small/rust/Cargo.toml tests/fixtures/small/rust/Cargo.lock $out/
{ grep -o '#!\[allow([^]]*)\]' Leanto/Cli/Gen/Rust.lean; echo 'mod num;'; echo 'pub mod rt;'
  for f in $out/src/*.rs; do b=$(basename $f .rs); case $b in num|rt|check|lib) ;; *) echo "pub mod $b;" ;; esac; done; } > $out/src/lib.rs
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/ops.json $out/ops.json; else dev lake env lean --run ../tests/fixtures/small/Vectors.lean > $out/ops.json; fi; } || { head -c 2000 $out/ops.json; exit 1; }
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/samples.json $out/samples.json; else dev lake env lean --run ../tests/fixtures/small/SampleVectors.lean > $out/samples.json; fi; } || { head -c 2000 $out/samples.json; exit 1; }
# the crate allows the clippy lints that the generated code knowingly breaks (Leanto/Cli/Gen/Rust.lean)
# At once: the generated code, and that the model that the proofs are about gives what rustc's programs give (functions made at
# random; a crate of its own, for the two are built differently)
{ bash -c "cd $out && cargo clippy -q --locked --color never --lib -- -D warnings && cargo run -q --release --locked --bin check ."; } & a=$!
{ mkdir -p $out/model/src && cp Leanto/Backend/Rust/{rt,num}.rs $out/model/src/ && cp tests/fixtures/small/rust/Cargo.{toml,lock} $out/model/ &&
  { dev lake env lean --run ../tests/fixtures/small/RandomRust.lean > $out/model/src/check.rs || { head -c 2000 $out/model/src/check.rs; false; }; } &&
  bash -c "cd $out/model && cargo run -q --locked --color never --bin check"; } & b=$!
# (and that the model of the runtime's own text gives what rustc's programs give, of lists that are held twice or once)
{ t=$out/rt; mkdir -p $t/src && cp Leanto/Backend/Rust/{rt,num}.rs $t/src/ && cp tests/fixtures/small/rust/Cargo.{toml,lock} $t/ &&
  { dev lake env lean --run ../tests/fixtures/small/RandomRtRust.lean > $t/src/check.rs || { head -c 2000 $t/src/check.rs; false; }; } &&
  bash -c "cd $t && cargo run -q --locked --color never --bin check"; } & c=$!
# (and that leanto reads what syn, the parser that Rust's macros use, reads: random functions, and the generated files' own)
{ t=$out/read; mkdir -p $t && cp -r tests/fixtures/small/rust/read/. $t/ &&
  read_() { dev lake env lean --run ../tests/fixtures/small/ReadRust.lean "$@"; } &&
  { read_ random 20000 > $t/random.jsonl & r=$!
    read_ files 150 $(for f in $out/src/*.rs; do case $(basename $f .rs) in num|rt|check|lib) ;; *) echo ../$f ;; esac; done) > $t/files.jsonl && wait $r; } &&
  bash -c "cd $t && cargo build -q --locked --color never && ./target/debug/reads random.jsonl 700 && ./target/debug/reads files.jsonl 900"; } & d=$!
failed=0; for p in $a $b $c $d; do wait $p || failed=1; done; exit $failed
