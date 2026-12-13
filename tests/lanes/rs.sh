# Lane rs: the generated crate and the tests crate (tests/rs, a workspace
# holding both) pass cargo clippy -D warnings; a crate of plain numbers has
# no bignum dependency, one of string positions still turns on Nat; features
# only add (--no-default-features, --features bigint); redundant clones no
# more than tests/rs/redundant-clones; a type parameter named
# like a type of the crate; then cargo test. Build output: .lake/rs-target.
. tests/lanes/lib.sh
export CARGO_TARGET_DIR=/work/.lake/rs-target RUSTFLAGS="-D warnings"
# the extra trees the build lane generates under $S/gen, and gen_core's
# (a missing one used to fail as a cryptic `cd: no such directory`)
for d in plainrs plainposrs pyonlyrs borrow_val borrow_ref money_val money_ref validators_val validators_ref; do
  need_dir "$S/gen/$d" "the build lane's Rust gen jobs (tests/lanes/build.sh)"
done
need_dir tests/rs/gen "the build lane's gen_core job: gen Fixtures --to rs --borrow-params (tests/lanes/gen.sh)"
need_dir tests/rs/apigen "the build lane's gen_core job: gen Fixtures.ApiJson --to rs --json api (tests/lanes/gen.sh)"
rs() { (cd tests/rs && sh -c "$1"); }
step "rust: cargo clippy -D warnings (generated crate, tests)"
rs "cargo clippy -q --locked -p fixtures -- -D warnings && cargo clippy -q --locked -p fixtures_api_json -- -D warnings && cargo clippy -q --locked --tests -p leanto-rs-tests -- -D warnings"
# clippy::redundant_clone (a nursery lint) over the generated crate: the
# count may only go down (tests/rs/redundant-clones; audit/rs R18)
step "rust: redundant clones in the generated crate, at most tests/rs/redundant-clones"
clones="$(rs "cargo clippy -q --locked -p fixtures -- --cap-lints warn -W clippy::redundant_clone 2>&1 | grep -c '^warning: redundant clone'" || true)"
max="$(cat tests/rs/redundant-clones)"
if $update; then echo "$clones" > tests/rs/redundant-clones
elif [ "$clones" -gt "$max" ]; then
  echo "generated Rust has $clones redundant clones, more than tests/rs/redundant-clones ($max): cargo clippy -p fixtures -- -W clippy::redundant_clone lists them" >&2
  exit 1
elif [ "$clones" -lt "$max" ]; then
  echo "  $clones (fewer than $max: bin/test --update records it)"
fi
step "rust: a crate of plain numbers has no bignum dependency (Fixtures/PlainNumbers.lean)"
grep -q '^default = \[\]' "$S/gen/plainrs/Cargo.toml" || { echo "Fixtures.PlainNumbers: the crate enables bigint" >&2; exit 1; }
(cd "$S/gen/plainrs" && cargo clippy -q --offline -- -D warnings && tree="$(cargo tree --offline -e normal)" && ! echo "$tree" | grep -q num-)
step "rust: string positions alone still turn on Nat (Fixtures/PlainStrPos.lean)"
(cd "$S/gen/plainposrs" && cargo clippy -q --offline -- -D warnings)
step "rust: --no-default-features builds a crate that uses Nat (audit/rs R17: features only add)"
# (in a target directory of its own: changing features rebuilds the crate)
rs "CARGO_TARGET_DIR=/work/.lake/rs-target-nodefault cargo build -q --locked -p fixtures --no-default-features"
# and a dependent that asks for `bigint` (as before R17) still resolves
rs "cargo build -q --locked -p fixtures --features bigint"
(cd "$S/gen/plainrs" && cargo clippy -q --offline --all-features -- -D warnings)
step "rust: a type parameter named like a type of the crate (Fixtures/PyOnly.lean: α is A_ next to struct A)"
(cd "$S/gen/pyonlyrs" && cargo clippy -q --offline -- -D warnings)
step "rust: read-only params are by value by default; &T/&str only with --borrow-params (Leanto/Backend/Rust.lean)"
val="$S/gen/borrow_val/src/fixtures/borrow_regress.rs"
ref="$S/gen/borrow_ref/src/fixtures/borrow_regress.rs"
# by value (leanto gen --to rs, no flag): a read-only Pool/String stays owned
if ! grep -qE "fn consume_pool\(pool: Pool\)" "$val" || grep -qE "fn consume_pool\(pool: &Pool\)" "$val"; then
  echo "by-value default did not keep a read-only parameter owned:"; grep -nE "fn (consume_pool|str_inplace_and_reuse)\(" "$val" || true; exit 1
fi
if ! grep -qE "fn str_inplace_and_reuse\(a: String, b: String, c: String\)" "$val"; then
  echo "by-value default borrowed a String parameter:"; grep -nE "fn str_inplace_and_reuse\\(" "$val" || true; exit 1
fi
# --borrow-params opts in: &T and &str appear
if ! grep -qE "fn consume_pool\(pool: &Pool\)" "$ref"; then
  echo "--borrow-params did not emit &T:"; grep -nE "fn consume_pool\\(" "$ref" || true; exit 1
fi
if ! grep -qE "fn str_inplace_and_reuse\(a: String, b: &str" "$ref"; then
  echo "--borrow-params did not emit &str:"; grep -nE "fn str_inplace_and_reuse\\(" "$ref" || true; exit 1
fi
# both ABI forms compile and lint clean (the borrow checker is the arbiter)
for d in "$S/gen/borrow_val" "$S/gen/borrow_ref"; do
  (cd "$d" && cargo clippy -q --offline -- -D warnings) || { echo "rust: generated crate under $d fails clippy"; exit 1; }
done
# Fixtures.ApiNameClash (--json api): T beside T_api must compile, not just
# have distinct codec names (the build lane greps those; cargo is the arbiter
# for the whole generated crate)
(cd "$S/gen/apinameclash" && cargo clippy -q --offline -- -D warnings) || { echo "rust: generated crate under $S/gen/apinameclash fails clippy"; exit 1; }
# the Float/IntN examples (Examples/Money.lean, Examples/Validators.lean)
# compile and lint clean under both ABIs too: by-value (money_val,
# validators_val) and --borrow-params (money_ref, validators_ref)
for d in "$S/gen/money_val" "$S/gen/money_ref" "$S/gen/validators_val" "$S/gen/validators_ref"; do
  (cd "$d" && cargo clippy -q --offline -- -D warnings) || { echo "rust: generated Examples crate under $d fails clippy"; exit 1; }
done
step "rust: the printed function bodies parse back (syn) to the trees they were printed from (tests/rs-ast, Leanto/Backend/RustAst.lean)"
# generate Fixtures once more with the tree log on (LEANTO_RS_AST_LOG: no effect on the output), then
# parse every printed body of a function the proved link accepted and compare its canonical form
astd="$S/rs-ast"; rm -rf "$astd"; mkdir -p "$astd"
(cd /work/dev && LEANTO_RS_AST_LOG="$astd/ast.log" lake exe leanto gen Fixtures --to rs --out "$astd/gen" --borrow-params >/dev/null)
(cd tests/rs-ast && CARGO_TARGET_DIR=/work/.lake/rs-ast-target cargo run -q --release --locked -- "$astd/ast.log" "$astd/gen/src")
step "rust: the conformance vectors through the Rust trees' semantics (leanto-ir-eval --rust-ast; Correctness/Target/Rust/Sem.lean)"
# every function the backend built and checked a tree for runs as that tree, the rest as the IR; Lean's own
# results (tests/vectors/replay.json, cases.json) must come out the same. (The compiled crate gives the same
# results in this lane's `cargo test`, which is what ties the printed spelling to the trees' meaning.)
need_file tests/vectors/replay.json "the build lane's vector runs in gen_run (tests/lanes/gen.sh; bin/gen core)"
need_file tests/vectors/cases.json "the build lane's vector runs in gen_run (tests/lanes/gen.sh; bin/gen core)"
(cd /work/dev && lake exe leanto-ir-eval --arg-limit=1000 --rust-ast /work/tests/vectors/replay.json /work/tests/vectors/cases.json)
step "rust: cargo test"
rs "cargo test -q --locked"
step "the Rust runtime's crates.io package: packaged exactly, built from the .crate, used by generated code (tests/packaging/crates.sh)"
sh tests/packaging/crates.sh "$S"
