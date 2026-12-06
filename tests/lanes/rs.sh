# Lane rs: the generated crate and the tests crate (tests/rs, a workspace
# holding both) pass cargo clippy -D warnings; a crate of plain numbers has
# no bignum dependency, one of string positions still turns on Nat; features
# only add (--no-default-features, --features bigint); a type parameter named
# like a type of the crate; then cargo test. Build output: .lake/rs-target.
. tests/lanes/lib.sh
export CARGO_TARGET_DIR=/work/.lake/rs-target RUSTFLAGS="-D warnings"
rs() { (cd tests/rs && sh -c "$1"); }
step "rust: cargo clippy -D warnings (generated crate, tests)"
rs "cargo clippy -q --locked -p fixtures -- -D warnings && cargo clippy -q --locked --tests -p leanto-rs-tests -- -D warnings"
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
step "rust: cargo test"
rs "cargo test -q --locked"
