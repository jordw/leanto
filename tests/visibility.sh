#!/usr/bin/env bash
# Fixtures/Visibility.lean in every language: `price`, `usesLeanto` and
# `Quote` are public; `roundUp` (`@[leanto private]`), `addTax` and `total`
# (untagged, used) and `Scratch` are private; `unused` (`@[leanto private]`,
# used by nothing) is not generated. Reads the snapshots under tests/*/gen,
# which bin/test has just compared with fresh output.
set -euo pipefail
cd "$(dirname "$0")/.."
failed=false
has() { # file, extended regex, what
  if ! grep -Eq -- "$2" "$1"; then echo "visibility: $1: expected $3 ($2)" >&2; failed=true; fi
}
hasnt() {
  if grep -Eq -- "$2" "$1"; then echo "visibility: $1: unexpected $3 ($2)" >&2; failed=true; fi
}

f=tests/ts/gen/Fixtures/Visibility.ts
has "$f" '^export function price\(' "public function"
has "$f" '^export interface Quote ' "public type"
has "$f" '^function roundUp\(' "private function"
has "$f" '^function addTax\(' "private function"
has "$f" '^/\*\* @internal \*/ export interface Scratch ' "internal type"
hasnt "$f" 'unused' "unreached @[leanto private] declaration"

f=tests/rs/gen/src/fixtures/visibility.rs
has "$f" '^pub fn price\(' "public function"
has "$f" '^pub struct Quote ' "public type"
has "$f" '^pub\(crate\) fn round_up\(' "crate-private function"
has "$f" '^pub\(crate\) struct Scratch ' "crate-private type"
hasnt "$f" 'unused' "unreached @[leanto private] declaration"

f=tests/go/gen/fixtures/visibility/visibility.go
has "$f" '^func Price\(' "exported function"
has "$f" '^type Quote struct' "exported type"
has "$f" '^func roundUp\(' "unexported function"
has "$f" '^type scratch struct' "unexported type"
hasnt "$f" '[Uu]nused' "unreached @[leanto private] declaration"

f=tests/java/gen/fixtures/Visibility.java
has "$f" 'public static Quote price\(' "public method"
has "$f" 'public record Quote\(' "public type"
has "$f" 'private static BigInteger roundUp\(' "private method"
has "$f" 'private record Scratch\(' "private type"
hasnt "$f" 'unused' "unreached @[leanto private] declaration"

f=tests/py/gen/fixtures/visibility.py
has "$f" '^__all__: list\[str\] = \["Quote", "price", "quote_codec", "uses_leanto"\]$' "__all__ of the public names"
has "$f" '^def _round_up\(' "private function"
has "$f" '^class _Scratch' "private class"
hasnt "$f" 'unused' "unreached @[leanto private] declaration"

f=tests/rb/gen/fixtures/visibility.rb
has "$f" 'private_constant :Scratch$' "private constant"
has "$f" 'private_class_method :add_tax, :round_up, .*:total' "private module functions"
hasnt "$f" 'unused' "unreached @[leanto private] declaration"

# and Ruby enforces it
if ruby -e 'require_relative "tests/rb/gen/fixtures/visibility"; Fixtures::Visibility.round_up(1)' 2>/dev/null; then
  echo "visibility: Ruby: a private module function could be called" >&2; failed=true
fi
ruby -e 'require_relative "tests/rb/gen/fixtures/visibility"; exit(Fixtures::Visibility.price([5]).cents == 10 ? 0 : 1)' ||
  { echo "visibility: Ruby: the public function failed" >&2; failed=true; }

if $failed; then exit 1; fi
echo "visibility: ok"
