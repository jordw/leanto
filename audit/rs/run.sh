#!/bin/sh
# Differential run of one probe module: Lean's own `report` against the
# generated Rust crate's `report()`. Run inside the dev image from the repo
# root:  bin/dev sh audit/rs/run.sh Num      (module Probe.Num)
# Prints the diff (empty = agree). Output in audit/rs/out/<name>.{lean,rs}.txt
set -eu
cd "$(dirname "$0")"
m="$1"; low="$(echo "$m" | tr '[:upper:]' '[:lower:]')"
fn="${2:-report}"
lake build -q "Probe.$m"
rm -rf "gen/$low"
lake exe leanto gen "Probe.$m" --to rs --out "gen/$low" > /dev/null
mkdir -p out .lake/main
printf 'import Probe.%s\ndef main : IO Unit := (Probe.%s.%s).forM IO.println\n' "$m" "$m" "$fn" > ".lake/main/$m.lean"
lake env lean --run ".lake/main/$m.lean" > "out/$low.lean.txt" 2> "out/$low.lean.err" || true
pkg="$(sed -n 's/^name = "\(.*\)"$/\1/p' "gen/$low/Cargo.toml")"
h=".lake/harness/$low"; mkdir -p "$h/src"
cat > "$h/Cargo.toml" <<T
[package]
name = "harness_$low"
version = "0.1.0"
edition = "2024"
[dependencies]
g = { path = "../../../gen/$low", package = "$pkg" }
[workspace]
T
snake="$(echo "$fn" | sed 's/\([A-Z]\)/_\L\1/g')"
modp="$(echo "$m" | sed 's/\([a-z0-9]\)\([A-Z]\)/\1_\2/g' | tr '[:upper:]' '[:lower:]')"
echo "fn main() { for l in g::probe::$modp::$snake().iter() { println!(\"{l}\"); } }" > "$h/src/main.rs"
CARGO_TARGET_DIR=/work/.lake/rs-target cargo run -q --offline --release --manifest-path "$h/Cargo.toml" > "out/$low.rs.txt" 2> "out/$low.rs.err" || { echo "== cargo failed:"; head -60 "out/$low.rs.err"; exit 1; }
diff "out/$low.lean.txt" "out/$low.rs.txt" && echo "== $m: Lean and Rust agree ($(wc -l < "out/$low.lean.txt") lines)"
