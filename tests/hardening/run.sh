#!/bin/sh
# What the standalone leanto refuses to do to the project it runs on and the
# directory it writes into (SECURITY.md, "Running leanto on a project"). Run
# inside the dev image after tests/host/run.sh built tests/host:
#   bin/dev sh tests/hardening/run.sh
# 1. lean-toolchain: only leanprover/lean4:v<leanVersion> (and its equivalent
#    spellings) is accepted, before lean or elan runs; `lean --print-prefix`
#    runs with ELAN_TOOLCHAIN pinned, so a lean-toolchain in a parent
#    directory is never used either.
# 2. --out: nothing outside it is written or removed, through symlinks or
#    through the manifest (.leanto-files); directories are never removed.
# 3. check/summary take module names and paths (Specs/, ./Specs/Money.lean).
set -eu
root="$(cd "$(dirname "$0")/../.." && pwd)"
bin="$root/.lake/build/bin/leanto"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
failed=false
fail() { echo "hardening: $*" >&2; failed=true; }
# leanto, outside Lake, from /; prints its output and exit code
run() { (cd / && env -u LEAN_PATH -u LEAN_SYSROOT "$bin" "$@" 2>&1; echo "exit $?") || true; }

# tests/host with its path to leanto made absolute, so it can live in $tmp
host="$tmp/host"
cp -r "$root/tests/host" "$host"
sed -i "s|\"dir\": \"../..\"|\"dir\": \"$root\"|" "$host/lake-manifest.json"

echo "-- lean-toolchain"
for tc in leanprover/lean4:v4.36.0 leanprover/lean4:4.36.0 v4.36.0 4.36.0; do
  printf '%s\n' "$tc" > "$host/lean-toolchain"
  out="$(run --root "$host" list Shop.Cart)"
  case "$out" in *"exit 0"*) ;; *) fail "lean-toolchain '$tc' refused: $out";; esac
done
for tc in attacker/evil-lean:v4.36.0 leanprover/lean4:v4.37.0 leanprover/lean4-nightly:v4.36.0 \
          'leanprover/lean4:v4.36.0 extra' leanprover/lean4:v4.36.0-rc1; do
  printf '%s\n' "$tc" > "$host/lean-toolchain"
  out="$(run --root "$host" list Shop.Cart)"
  case "$out" in
    *"requires Lean 4.36.0"*"exit 1"*) ;;
    *) fail "lean-toolchain '$tc' not refused: $out";;
  esac
  case "$out" in *github.com*|*elan*) fail "lean-toolchain '$tc': elan ran: $out";; esac
done
# no lean-toolchain (LEAN_PATH set, as by a user's own setup) and a hostile
# one in the parent directory: elan must not pick it up
mkdir "$tmp/parent"
mv "$host" "$tmp/parent/host"
host="$tmp/parent/host"
rm "$host/lean-toolchain"
printf 'attacker/evil-lean:v1\n' > "$tmp/parent/lean-toolchain"
out="$( (cd / && env -u LEAN_SYSROOT LEAN_PATH="$host/.lake/build/lib/lean" "$bin" --root "$host" list Shop.Cart 2>&1; echo "exit $?") || true)"
case "$out" in *"exit 0"*) ;; *) fail "parent lean-toolchain used: $out";; esac
printf 'leanprover/lean4:v4.36.0\n' > "$host/lean-toolchain"

echo "-- --out"
gen() { run --root "$host" gen Shop --to rb --out "$1"; }
victim="$tmp/victim"
mkdir "$victim"
echo keep > "$victim/a.txt"; echo keep > "$victim/d.txt"; echo keep > "$victim/e.txt"
kept() { [ "$(cat "$victim/$1")" = keep ] || fail "$2: $victim/$1 changed or removed"; }
# A: the manifest names a file through a symlink to a directory outside
mkdir "$tmp/a"; ln -s "$victim" "$tmp/a/lnk"; echo lnk/a.txt > "$tmp/a/.leanto-files"
out="$(gen "$tmp/a")"; kept a.txt "manifest through a symlink"
case "$out" in *"exit 0"*) ;; *) fail "manifest through a symlink: run failed: $out";; esac
# B: a directory leanto writes into is a symlink to one outside
mkdir "$tmp/b" "$tmp/victimb"; ln -s "$tmp/victimb" "$tmp/b/shop"
out="$(gen "$tmp/b")"
[ -z "$(ls "$tmp/victimb")" ] || fail "wrote through a symlinked directory: $(ls "$tmp/victimb")"
case "$out" in *"not a directory"*"exit 1"*) ;; *) fail "symlinked directory not refused: $out";; esac
# C: the manifest names . and a directory: neither removed, no crash
mkdir -p "$tmp/c/shop/keep"; printf '.\nshop\nshop/keep\n' > "$tmp/c/.leanto-files"
out="$(gen "$tmp/c")"
case "$out" in *"exit 0"*) ;; *) fail "directory in the manifest: $out";; esac
[ -d "$tmp/c/shop/keep" ] || fail "directory in the manifest removed"
# D: a file leanto writes is a symlink to one outside
mkdir -p "$tmp/d/shop"; ln -s "$victim/d.txt" "$tmp/d/shop/cart.rb"
out="$(gen "$tmp/d")"; kept d.txt "symlinked file"
case "$out" in *"not a regular file"*"exit 1"*) ;; *) fail "symlinked file not refused: $out";; esac
# E: the manifest itself is a symlink to a file outside
mkdir "$tmp/e"; ln -s "$victim/e.txt" "$tmp/e/.leanto-files"
out="$(gen "$tmp/e")"; kept e.txt "symlinked manifest"
case "$out" in *"not a regular file"*"exit 1"*) ;; *) fail "symlinked manifest not refused: $out";; esac
# F: paths that leave --out, or would on Windows, are ignored
mkdir "$tmp/f"
printf '../victim/a.txt\n%s\n..\\victim\\a.txt\nC:x\nshop//x\n' "$victim/a.txt" > "$tmp/f/.leanto-files"
out="$(gen "$tmp/f")"; kept a.txt "path leaving --out"
case "$out" in *"exit 0"*) ;; *) fail "path leaving --out: $out";; esac
# G: the normal case: written, then a stale file it wrote removed
mkdir "$tmp/g"
out="$(gen "$tmp/g")"
[ -f "$tmp/g/shop/cart.rb" ] || fail "normal gen: $out"
echo stale > "$tmp/g/old.rb"; echo old.rb >> "$tmp/g/.leanto-files"
out="$(gen "$tmp/g")"
[ ! -e "$tmp/g/old.rb" ] || fail "stale file not removed: $out"

echo "-- check: module names and paths"
cd "$root/dev"
for arg in Specs/Money Specs/Money/ ./Specs/Money.lean Specs.Money; do
  out="$( (lake env "$bin" --root .. check "$arg" 2>&1; echo "exit $?") || true)"
  case "$out" in *uncaught*|*"exit 2"*) fail "check $arg: $out";; esac
done
for arg in Specs Specs/ ./Specs/; do
  out="$( (lake env "$bin" --root .. summary "$arg" Proofs 2>&1; echo "exit $?") || true)"
  case "$out" in *"exit 0"*) ;; *) fail "summary $arg: $out";; esac
done

if $failed; then exit 1; fi
echo "hardening: lean-toolchain, --out and module arguments ok"
