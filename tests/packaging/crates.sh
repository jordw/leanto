#!/bin/sh
# The Rust runtime's crates.io package (runtime/rs/Cargo.toml), packaged the
# way the release publishes it: run by lane rs (tests/lanes/rs.sh) in the dev
# container, from the repository root: `crates.sh <scratch dir>`.
#   1. the manifest is publishable: no publish = false, the metadata crates.io
#      requires (description, license, repository, readme, keywords,
#      categories, rust-version), no path or git dependency, and the `bigint`
#      feature over the num-* crates preserved
#   2. `cargo package --list` is exactly the runtime sources: rt.rs, the
#      manifest, the README and the LICENSE (Cargo's own generated files
#      aside, which are named below)
#   3. `cargo package` builds leanto-runtime-<version>.crate; the unpacked
#      crate builds with the default features (bigint) and without them
#   4. a tree generated with `--runtime package` builds against the unpacked
#      .crate through a path override (the generated Cargo.toml's git
#      dependency rewritten to the unpacked crate, as tests/runtimes(run.sh)
#      rewrites the git URL to a local repository for the git form)
#   5. `cargo publish --dry-run` succeeds where the index can be reached
#      (it asks crates.io read-only whether the version is free); offline it
#      stops at that question, which is reported, not hidden: the packaging
#      and the build verification above are the offline checks
#   6. bin/crates-upload publishes the exact packed .crate bytes (cargo
#      publish would re-pack the unpacked crate, and re-packaging changes
#      the sha256: measured 2026-12-10, .cargo_vcs_info.json dropped and
#      Cargo.toml.orig rewritten): a stub crates.io (127.0.0.1) checks the
#      PUT body's framing, that the uploaded bytes hash to the packed
#      .crate, and that the metadata matches `cargo metadata` of the
#      unpacked crate; --dry-run needs no network; a sha256 that differs
#      from SHA256SUMS (or a missing SHA256SUMS line) is refused before
#      any request; the outcome is what the stub then holds: a 200 with
#      `errors` fails, a lost answer or a rerun ("already exists") succeeds
#      only when the version holds this .crate's sha256
# Nothing is published: --dry-run aborts the upload (cargo's own words), and
# section 6 uploads only to the stub. Real crates.io is never contacted
# except by section 5's read-only index question.
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
d="$(mkdir -p "$1/packaging-rs" && cd "$1/packaging-rs" && pwd)"
rm -rf "$d"/*
version="$(sed -n 's/^version = "\(.*\)"/\1/p' "$root/lakefile.toml")"
[ -n "$version" ] || { echo "packaging-rs: no version in lakefile.toml"; exit 1; }
vid="$(echo "$version" | tr -c '[:alnum:]\n' _)"
manifest="$root/runtime/rs/Cargo.toml"
crate="leanto-runtime-$version.crate"

fail() { echo "packaging-rs: $*" >&2; exit 1; }

# 1. publishable metadata, and no path/git dependency (crates.io rejects both)
grep -q '^publish = false' "$manifest" \
  && fail "runtime/rs/Cargo.toml says publish = false: the crate cannot be published"
python - "$manifest" "$version" <<'PY'
import sys, tomllib
path, version = sys.argv[1], sys.argv[2]
with open(path, "rb") as f:
    m = tomllib.load(f)
p = m["package"]
def need(cond, msg):
    if not cond:
        sys.exit(f"packaging-rs: {msg} (runtime/rs/Cargo.toml)")
need(p["name"] == "leanto-runtime", "the package name is not leanto-runtime")
need(p["version"] == version, f"the package version is {p['version']!r}, lakefile.toml says {version}")
need(p.get("license") == "MIT", "license is not MIT")
need(bool(p.get("description")), "no description")
need(p.get("repository") == "https://github.com/jordw/leanto", "repository is not the leanto repository")
need(p.get("readme") == "README.md", "readme is not README.md")
need(1 <= len(p.get("keywords", [])) <= 5, "keywords: crates.io takes at most 5")
need(bool(p.get("categories")), "no categories")
# the real MSRV: rt.rs uses let-chains (stable in 1.88; 1.87 rejects them),
# determined by building with 1.88.0 (ok) and 1.87.0 (fails) -- see
# proposals/crates-package.md
need(p.get("rust-version") == "1.88", f"rust-version is {p.get('rust-version')!r}, expected the measured MSRV 1.88")
need(m["lib"]["name"] == "leanto_runtime" and m["lib"]["path"] == "rt.rs", "the lib is not leanto_runtime at rt.rs")
for dep, spec in m["dependencies"].items():
    need(isinstance(spec, dict) and "path" not in spec and "git" not in spec,
         f"{dep} is a path or git dependency (crates.io accepts version dependencies only)")
feats = m["features"]
need("bigint" in feats, "the bigint feature is gone")
for dep in ["num-bigint", "num-integer", "num-traits"]:
    need(any(dep in f for f in feats["bigint"]), f"bigint does not enable {dep}")
    need(m["dependencies"][dep].get("optional") is True, f"{dep} is not optional")
print("packaging-rs: publishable metadata (description, license MIT, repository, README, keywords, categories, rust-version 1.88, bigint feature)")
PY
[ -f "$root/runtime/rs/README.md" ] || fail "runtime/rs/README.md (the manifest's readme) does not exist"
cmp -s "$root/runtime/rs/LICENSE" "$root/LICENSE" \
  || fail "runtime/rs/LICENSE differs from the repository's LICENSE (it is a symlink to it)"

# 2. exactly the runtime sources, as cargo package lists them
want=".cargo_vcs_info.json
Cargo.toml
Cargo.toml.orig
LICENSE
README.md
rt.rs"
got="$(cd "$root/runtime/rs" && cargo package --list --exclude-lockfile --offline --allow-dirty 2>/dev/null | sort)"
if [ "$got" != "$want" ]; then
  # a dirty tree has no .cargo_vcs_info.json to list
  if [ "$got" = "$(printf '%s\n' "$want" | grep -v cargo_vcs_info)" ]; then
    echo "packaging-rs: (no .cargo_vcs_info.json: packaging a dirty tree)"
  else
    echo "packaging-rs: cargo package --list:"; echo "$got"
    echo "expected exactly:"; echo "$want"
    exit 1
  fi
fi
echo "packaging-rs: cargo package --list is exactly the runtime sources (rt.rs, Cargo.toml, README.md, LICENSE)"

# 3. package it, unpack it, build it both ways
cargo package --offline --allow-dirty --exclude-lockfile --target-dir "$d/target" \
  --manifest-path "$manifest" > "$d/package.log" 2>&1 \
  || { cat "$d/package.log"; fail "cargo package failed"; }
[ -f "$d/target/package/$crate" ] || fail "cargo package wrote no $crate"
listed="$(tar -tzf "$d/target/package/$crate" | sed "s|^leanto-runtime-$version/||" | sort)"
want_tar="$(printf '%s\n' "$want" | grep -v cargo_vcs_info | sort)"
[ "$listed" = "$want_tar" ] || [ "$listed" = "$(printf '%s\n' "$want" | sort)" ] \
  || { echo "packaging-rs: the .crate holds:"; echo "$listed"; exit 1; }
mkdir -p "$d/unpacked"
tar -xzf "$d/target/package/$crate" -C "$d/unpacked"
pkg="$d/unpacked/leanto-runtime-$version"
cmp -s "$pkg/LICENSE" "$root/LICENSE" || fail "the packaged LICENSE differs from the repository's"
(cd "$pkg" && cargo build -q --offline) || fail "the unpacked crate does not build (default features = bigint)"
(cd "$pkg" && cargo build -q --offline --no-default-features) \
  || fail "the unpacked crate does not build (--no-default-features)"
echo "packaging-rs: $crate builds from the unpacked tarball, with and without bigint"

# 4. generated code (--runtime package) against the unpacked .crate, through
# a path override of its generated git dependency
gen="$d/gen-cart"
(cd "$root/dev" && lake exe leanto gen Examples.Cart --to rs --out "$gen" \
  --runtime package > /dev/null) || fail "leanto gen Examples.Cart --runtime package failed"
[ ! -f "$gen/src/rt.rs" ] || fail "a runtime file was written (--runtime package)"
grep -q '^pub use leanto_runtime as rt;' "$gen/src/lib.rs" \
  || fail "the generated code does not use the leanto_runtime crate"
grep -q "^leanto-runtime = { git = \"https://github.com/jordw/leanto\", tag = \"v$version\"" "$gen/Cargo.toml" \
  || fail "the generated Cargo.toml does not name the git dependency at v$version"
# the path override: the git dependency becomes the unpacked .crate
python - "$gen/Cargo.toml" "$pkg" <<'PY'
import sys, re
path, pkg = sys.argv[1], sys.argv[2]
s = open(path).read()
# only the git/tag pair becomes path=; default-features and features stay
s2 = re.sub(r'\{ git = "[^"]+", tag = "[^"]+",', f'{{ path = "{pkg}",', s, count=1)
assert s2 != s, "no git dependency to override"
open(path, "w").write(s2)
PY
grep -q "leanto-runtime = { path = \"$pkg\"" "$gen/Cargo.toml" \
  || { cat "$gen/Cargo.toml"; fail "the path override was not written into the generated Cargo.toml"; }
(cd "$gen" && cargo clippy -q --offline -- -D warnings) \
  || fail "generated code against the unpacked .crate fails clippy -D warnings"
echo "packaging-rs: generated Examples.Cart (--runtime package) builds against the unpacked $crate through a path override (clippy -D warnings)"

# 5. publish --dry-run: never uploads; needs the index, so offline is reported
if timeout 300 cargo publish --dry-run --allow-dirty --manifest-path "$manifest" > "$d/dry-run.log" 2>&1; then
  echo "packaging-rs: cargo publish --dry-run succeeded (nothing uploaded)"
elif grep -qE 'attempting to make an HTTP request|failed to update|Unable to update|offline|network|dns|connect|timed out' "$d/dry-run.log"; then
  echo "packaging-rs: cargo publish --dry-run needs the crates.io index; offline here, so it stopped there (see log below)"
  tail -n 3 "$d/dry-run.log"
else
  cat "$d/dry-run.log"
  fail "cargo publish --dry-run failed (not a network stop)"
fi

# 6. bin/crates-upload: the exact packed bytes to crates.io, against a stub.
# cargo publish cannot take the .crate file, and re-packaging the unpacked
# crate changes its sha256 (see the header), so the release uploads the
# packed file itself; this checks that upload offline in both shapes.
packed="$d/target/package/$crate"
(cd "$d/target/package" && sha256sum "$crate") > "$d/SHA256SUMS"
(cd "$pkg" && cargo metadata -q --offline --format-version 1 --no-deps \
  > "$d/cargo-metadata.json") || fail "cargo metadata of the unpacked crate failed"
check_body() { # <body> [request-json] [authorization]
  if [ -n "${2:-}" ]; then
    python "$root/tests/packaging/check_crates_body.py" "$1" "$packed" \
      "$d/cargo-metadata.json" "$pkg" --request-json "$2" --authorization "$3"
  else
    python "$root/tests/packaging/check_crates_body.py" "$1" "$packed" \
      "$d/cargo-metadata.json" "$pkg"
  fi
}
# 6a. --dry-run: body written, framing + exact bytes + metadata validated,
# and no network (the API URL is unroutable and the run still succeeds)
python "$root/bin/crates-upload" "$packed" --sha256sums "$d/SHA256SUMS" \
  --dry-run --body-out "$d/body.bin" --api-url "http://127.0.0.1:1/api/v1/crates/new" \
  || fail "bin/crates-upload --dry-run failed"
check_body "$d/body.bin" || fail "the --dry-run body does not match the packed .crate and cargo metadata"
echo "packaging-rs: bin/crates-upload --dry-run: framing, exact packed bytes and cargo-metadata fields validated, no network"
# 6a'. a category crates.io does not have (a released crate's, refused with HTTP 400 at
# the real upload) fails the dry run, naming it
if python -I - "$root/bin/crates-upload" 2> "$d/cat.log" <<'PY'
import runpy, sys
m = runpy.run_path(sys.argv[1], run_name="crates_upload")
m["check_categories"](["development-tools", "development-tools::code-generators"])
PY
then fail "bin/crates-upload accepted a category crates.io does not have"; fi
grep -q 'development-tools::code-generators' "$d/cat.log" || { cat "$d/cat.log"; fail "the category refusal did not name it"; }
echo "packaging-rs: bin/crates-upload refuses a category crates.io does not have, by name"
# the stub crates.io on 127.0.0.1
stub_port_file="$d/stub-port"
python "$root/tests/packaging/crates_upload_stub.py" "$d/stub" "$stub_port_file" &
stub=$!
trap 'kill $stub 2>/dev/null || true' EXIT INT TERM
i=0
until [ -s "$stub_port_file" ]; do
  i=$((i + 1)); [ "$i" -lt 100 ] || fail "the crates.io stub did not start"
  sleep 0.1
done
stub_url="http://127.0.0.1:$(cat "$stub_port_file")/api/v1/crates/new"
# 6b. a real (stub) upload: PUT with the token, the exact bytes, the metadata
CRATES_TOKEN=packaging-test-token python "$root/bin/crates-upload" "$packed" \
  --sha256sums "$d/SHA256SUMS" --api-url "$stub_url" \
  || fail "bin/crates-upload against the stub failed"
check_body "$d/stub/request-1.body" "$d/stub/request-1.json" "packaging-test-token" \
  || fail "the stub's received body does not match the packed .crate and cargo metadata"
echo "packaging-rs: bin/crates-upload to the stub: PUT /api/v1/crates/new, Authorization sent, uploaded bytes hash to the packed .crate, metadata matches cargo metadata"
# 6c. a sha256 that differs from SHA256SUMS is refused before any request
printf '0000000000000000000000000000000000000000000000000000000000000000  %s\n' "$crate" > "$d/bad-sums"
if CRATES_TOKEN=packaging-test-token python "$root/bin/crates-upload" "$packed" \
     --sha256sums "$d/bad-sums" --api-url "$stub_url" 2> "$d/bad.log"; then
  fail "bin/crates-upload uploaded bytes SHA256SUMS does not match"
fi
grep -q 'refusing to upload' "$d/bad.log" || { cat "$d/bad.log"; fail "the sha256 refusal did not say so"; }
[ ! -f "$d/stub/request-2.body" ] || fail "the refused upload still reached the stub"
# 6d. a SHA256SUMS with no line for this .crate is likewise refused
printf '0000000000000000000000000000000000000000000000000000000000000000  other.crate\n' > "$d/no-line-sums"
if CRATES_TOKEN=packaging-test-token python "$root/bin/crates-upload" "$packed" \
     --sha256sums "$d/no-line-sums" --api-url "$stub_url" 2> "$d/no-line.log"; then
  fail "bin/crates-upload uploaded without a SHA256SUMS line for the .crate"
fi
grep -q 'no line for' "$d/no-line.log" || { cat "$d/no-line.log"; fail "the missing-line refusal did not say so"; }
[ ! -f "$d/stub/request-2.body" ] || fail "the no-line upload still reached the stub"
upload() { CRATES_TOKEN=packaging-test-token python "$root/bin/crates-upload" "$packed" --sha256sums "$d/SHA256SUMS" --api-url "$stub_url"; }
sum="$(awk '{ print $1 }' "$d/SHA256SUMS")"
# 6e. a rerun once published (crates.io: "already exists"): the version holds these bytes, so done
echo exists > "$d/stub/mode"
upload > "$d/rerun.log" 2>&1 || { cat "$d/rerun.log"; fail "a rerun of a published upload failed"; }
grep -q "is on crates.io with this .crate's sha256" "$d/rerun.log" || { cat "$d/rerun.log"; fail "the rerun did not say it found the bytes published"; }
# 6f. the same, but crates.io holds other bytes for the version: fails, naming both
echo 0000000000000000000000000000000000000000000000000000000000000000 > "$d/stub/published"
if upload > "$d/other.log" 2>&1; then fail "a rerun succeeded though crates.io holds other bytes"; fi
grep -q "holds leanto-runtime $version with sha256 0000" "$d/other.log" || { cat "$d/other.log"; fail "the checksum mismatch was not named"; }
# 6g. a 200 whose JSON lists errors is a refusal, not a publish
rm -f "$d/stub/published"; echo errors200 > "$d/stub/mode"
if upload > "$d/errors200.log" 2>&1; then fail "a 200 with errors was reported as published"; fi
grep -q "answered 200 with errors.*stub refusal" "$d/errors200.log" || { cat "$d/errors200.log"; fail "the 200-with-errors refusal was not named"; }
grep -q "is not on crates.io" "$d/errors200.log" || { cat "$d/errors200.log"; fail "the refusal did not say the version is not published"; }
# 6h. the upload lands but its answer is lost: the lookup finds it, so done
echo drop > "$d/stub/mode"
upload > "$d/drop.log" 2>&1 || { cat "$d/drop.log"; fail "an upload whose answer was lost failed though it landed"; }
grep -q "no answer" "$d/drop.log" && grep -q "with this .crate's sha256 $sum" "$d/drop.log" \
  || { cat "$d/drop.log"; fail "the lost answer was not reported, or the bytes not checked"; }
kill $stub 2>/dev/null || true
trap - EXIT INT TERM
echo "packaging-rs: bin/crates-upload refuses a sha256 mismatch and a missing SHA256SUMS line before any request"
echo "packaging-rs: bin/crates-upload: a 200 with errors fails; a rerun or a lost answer succeeds only when crates.io holds these bytes"
echo "packaging-rs: leanto-runtime $version: packaged exactly, builds from the .crate with and without bigint, and generated code builds against it"
