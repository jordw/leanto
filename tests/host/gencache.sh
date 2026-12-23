#!/bin/sh
# The gen cache (Leanto/Cli/Gen/Cache.lean, "The gen cache"), in the host project
# tests/host: a second gen with the same inputs writes what the first proved,
# byte for byte what a gen without the cache writes; a different option or a
# changed module is proved again. Run inside the dev image after tests/host/run.sh.
set -eu
cd "$(dirname "$0")"
fail() { echo "tests/host/gencache: $*" >&2; exit 1; }
t=.lake/gencache; rm -rf "$t" .lake/leanto-gen-cache; mkdir -p "$t"
mod=Shop/Cart.lean; cp "$mod" "$t/Cart.lean.orig"
trap 'cp "$t/Cart.lean.orig" "$mod"; lake build -q > /dev/null 2>&1 || true' EXIT
hit() { grep -q "proved before on these exact inputs" "$1"; }
lake build -q
lake exe leanto gen Shop --to ts --out "$t/a" 2> "$t/a.err"
hit "$t/a.err" && fail "the first gen reported a cache hit"
lake exe leanto gen Shop --to ts --out "$t/b" 2> "$t/b.err"
hit "$t/b.err" || { cat "$t/b.err"; fail "the second gen with the same inputs proved again"; }
LEANTO_GEN_CACHE=0 lake exe leanto gen Shop --to ts --out "$t/c" 2> "$t/c.err"
hit "$t/c.err" && fail "LEANTO_GEN_CACHE=0 used the cache"
diff -r "$t/a" "$t/b" || fail "a cached gen differs from the gen it came from"
diff -r "$t/a" "$t/c" || fail "a cached gen differs from a gen without the cache"
lake exe leanto gen Shop --to ts --out "$t/d" --ts-imports js 2> "$t/d.err"
hit "$t/d.err" && fail "a gen with another option used the cache"
lake exe leanto gen Shop --to rb --out "$t/e" 2> "$t/e.err"
hit "$t/e.err" && fail "a gen to another language used the cache"
printf '\n-- tests/host/gencache: a change to the module\ndef gencacheProbe : Nat := 1\n' >> "$mod"
lake build -q
lake exe leanto gen Shop --to ts --out "$t/f" 2> "$t/f.err"
hit "$t/f.err" && fail "a gen after the module changed used the cache"
diff -r "$t/a" "$t/f" || fail "an unrelated definition changed the output"
echo "gen cache: a hit writes exactly what the proof wrote; an option, a language or a module change proves again"
