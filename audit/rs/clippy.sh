#!/bin/sh
# Stricter lints than bin/test over the committed generated crate
# (tests/rs/gen): clippy pedantic + nursery, rustc unused/missing_docs.
# From the repo root (cargo in the dev image, python3 on the host):
#   bin/dev sh audit/rs/clippy.sh > .lake/clippy.json
#   python3 audit/rs/clippy_summary.py .lake/clippy.json > audit/rs/clippy-summary.txt
set -eu
cd "$(dirname "$0")/../../tests/rs"
export CARGO_TARGET_DIR=/work/.lake/rs-target-audit
touch gen/src/lib.rs
cargo clippy --offline --locked -p fixtures --message-format=json -- \
  -W clippy::pedantic -W clippy::nursery -W unused -W rust_2018_idioms -W missing_docs -W unreachable_pub \
  2>/dev/null
