#!/usr/bin/env bash
# Rust: values of each recursive type, a million deep, freed on a small stack (host.rs).
#   bash tests/fixtures/small/Fixtures/DeepFreeCheck/run.sh <gen root> [prefix]
set -euo pipefail
gen="${1:?usage: run.sh <gen root> [prefix]}"; pre="${2:-}"
dir="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$gen/${pre}rs/examples"
cp "$dir/host.rs" "$gen/${pre}rs/examples/deep_free_deep.rs"
# (in the target directory that the check of the fixtures filled)
cd "$gen/${pre}rs" && CARGO_TARGET_DIR="/work/.lake/rs-target-$pre" RUSTFLAGS="-D warnings" timeout 900 cargo run -q --example deep_free_deep
