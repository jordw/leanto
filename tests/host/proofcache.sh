#!/bin/sh
# The proof cache (Leanto/Small/ProofCache.lean), in the host project
# tests/host: a theorem is reused only if nothing it reaches changed. Editing
# a helper that a function calls (the function's own text unchanged) must have
# the kernel check the function's proofs again; output with the cache must be
# byte for byte the output without it. Run inside the dev image after
# tests/host/run.sh.
set -eu
cd "$(dirname "$0")"
fail() { echo "tests/host/proofcache: $*" >&2; exit 1; }
t=.lake/proofcache; rm -rf "$t" .lake/leanto-proof-cache; mkdir -p "$t"
mod=Shop/Cart.lean; cp "$mod" "$t/Cart.lean.orig"
trap 'cp "$t/Cart.lean.orig" "$mod"; lake build -q > /dev/null 2>&1 || true' EXIT
export LEANTO_GEN_CACHE=0 LEANTO_PROOF_CACHE=1   # the whole-gen cache would skip the proofs entirely
probe() { # probe <helper body>: Cart.lean with a helper and a function calling it
  cp "$t/Cart.lean.orig" "$mod"
  sed -i 's/^end Shop.Cart$//' "$mod"
  printf 'def pcHelper (n : Nat) : Nat := %s\n@[leanto] def pcCaller (n : Nat) : Nat := pcHelper n * 2\nend Shop.Cart\n' "$1" >> "$mod"
  lake build -q
}
gen() { rm -f "$t/$1.log"; SMALL_TIME="$t/$1.log" lake exe leanto gen Shop --to ts --out "$t/$1" > /dev/null 2>&1 || fail "gen $1 failed"; }
probe 'n + 1'
gen a
grep -q 'proof cache: hit' "$t/a.log" && fail "a cold cache reported a hit"
gen b
grep -q 'proof cache: miss' "$t/b.log" && { grep 'proof cache: miss' "$t/b.log"; fail "unchanged inputs were checked again"; }
grep -q 'proof cache: hit' "$t/b.log" || fail "the second gen reused nothing"
diff -r "$t/a" "$t/b" || fail "output with reused proofs differs"
probe 'n + 2'
gen c
grep 'proof cache: miss' "$t/c.log" | grep -q pcCaller ||
  { grep 'proof cache' "$t/c.log"; fail "pcCaller's proofs were reused after pcHelper, which it calls, changed"; }
grep 'proof cache: hit' "$t/c.log" | grep -q pcCaller &&
  { grep 'proof cache' "$t/c.log"; fail "a pcCaller proof was reused after pcHelper changed"; }
LEANTO_PROOF_CACHE=0 SMALL_TIME="$t/d.log" lake exe leanto gen Shop --to ts --out "$t/d" > /dev/null 2>&1 || fail "gen without the cache failed"
diff -r "$t/c" "$t/d" || fail "output with the proof cache differs from output without it"
echo "proof cache: a helper's change re-checks its callers' proofs; unchanged inputs are reused; output unchanged"
