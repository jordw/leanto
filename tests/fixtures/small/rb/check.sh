#!/usr/bin/env bash
# Proofs, then the generated Ruby: loaded with warnings on, and compared with Lean's own answers.
set -euo pipefail
cd "$(dirname "$0")/../../../.."
# (in the dev image: tests/lanes/<lane>.sh, or bin/dev bash tests/fixtures/small/rb/check.sh)
dev() { (cd dev && "$@"); }
out=.lake/rb-new; mkdir -p $out
cp Leanto/Backend/Ruby/rt.rb $out/
if [ -z "${SMALL_BUILT:-}" ]; then  # (lane build has built it)
  rm -f dev/.lake/build/lib/lean/tests/fixtures/small/ShowRb.{trace,olean}  # so that it writes its files again
  dev lake build Proofs Leanto.Backend.Ruby.RbText tests.fixtures.small.ShowRb > $out/build.log 2>&1 || { grep -A5 error $out/build.log; exit 1; }
fi
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/ops.json $out/ops.json; else dev lake env lean --run ../tests/fixtures/small/Vectors.lean > $out/ops.json; fi; } || { head -c 2000 $out/ops.json; exit 1; }
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/samples.json $out/samples.json; else dev lake env lean --run ../tests/fixtures/small/SampleVectors.lean > $out/samples.json; fi; } || { head -c 2000 $out/samples.json; exit 1; }
# At once: the generated code, that the model that the proofs are about gives what Ruby gives (methods made at random), and that
# leanto reads Ruby as Ruby's own parser does
ruby -w tests/fixtures/small/rb/check.rb & a=$!
{ m=.lake/rb-model; mkdir -p $m && cp Leanto/Backend/Ruby/rt.rb $m/ &&
  { dev lake env lean --run ../tests/fixtures/small/RandomRb.lean > $m/main.rb || { head -c 2000 $m/main.rb; false; }; } && ruby $m/main.rb; } & b=$!
{ r=.lake/rb-read; mkdir -p $r && read() { dev lake env lean --run ../tests/fixtures/small/ReadRb.lean "$@"; } &&
  { read random 12000 > $r/random.jsonl & read files 400 "$PWD"/$out/*.rb > $r/files.jsonl && wait $!; } &&
  ruby tests/fixtures/small/rb/read.rb $r/random.jsonl 1000 && ruby tests/fixtures/small/rb/read.rb $r/files.jsonl 400; } & c=$!
{ m=.lake/rb-rt; mkdir -p $m && cp Leanto/Backend/Ruby/rt.rb $m/ &&
  { dev lake env lean --run ../tests/fixtures/small/RandomRtRb.lean > $m/main.rb || { head -c 2000 $m/main.rb; false; }; } && ruby $m/main.rb; } & d=$!
failed=0; for p in $a $b $c $d; do wait $p || failed=1; done
[ $failed = 0 ] || exit 1

# The signatures (sig/, written beside each .rb): well formed, and about this code, both ways.
cp Leanto/Backend/Ruby/rt.rbs $out/sig/rt.rbs
rbs -I $out/sig validate
# ... laid out as Ruby is: what is in a module is indented
if grep -nE '^[^ #]' $out/sig/*.rbs | grep -vE ':(module .*|end)$'; then echo "sig: not indented"; exit 1; fi
ruby -w tests/fixtures/small/rb/sigcheck.rb $out
# ... and the check fails on a wrong signature: one more argument, a method left out, a type that is not there
neg=.lake/rb-neg
mutate() { # <what> <sed script> <the complaint to expect>
  rm -rf $neg; cp -R $out $neg; sed -i.bak "$2" $neg/sig/cart.rbs && rm $neg/sig/cart.rbs.bak
  if cmp -s $out/sig/cart.rbs $neg/sig/cart.rbs; then echo "negative control '$1' changed nothing"; exit 1; fi
  if [ "$1" = "an unknown type" ]; then
    rbs -I $neg/sig validate > $neg/out 2>&1 && { echo "rbs validate accepted $1"; exit 1; }
  else
    ruby tests/fixtures/small/rb/sigcheck.rb $neg > $neg/out 2>&1 && { echo "sigcheck accepted $1"; exit 1; }
  fi
  grep -q "$3" $neg/out || { echo "negative control '$1' failed for another reason:"; cat $neg/out; exit 1; }
  echo "negative control ok: $1"
}
mutate "an extra argument" 's/def self.tier_pct: (\(.*\)) ->/def self.tier_pct: (\1, ::Integer) ->/' "tier_pct"
mutate "a method left out" '/def self.subtotal/d' "subtotal: public in the Ruby"
mutate "a field that is not there" 's/attr_reader unit_cents:/attr_reader price:/' "price: in the signatures"
mutate "an unknown type" 's/::Cart::tier)/::Cart::Missing)/' "Missing"
# ... and the values: the checks above run again under RBS's runtime type checks of the public functions (their
# arguments and results against the signatures, whatever they hold), and fail with a wrong result type.
typed() { env RBS_TEST_TARGET="$targets" RBS_TEST_OPT="-I $1" RBS_TEST_LOGLEVEL=error ruby -rrbs/test/setup tests/fixtures/small/rb/check.rb; }
targets=$(cd $out && sed -n 's/^module \([A-Za-z]*\)$/\1/p' sig/*.rbs | sort -u | paste -sd, -)
typed $out/sig
rm -rf $neg; cp -R $out $neg; sed -i.bak 's/def self.tier_pct: (::Cart::tier) -> ::Integer/def self.tier_pct: (::Cart::tier) -> ::String/' $neg/sig/cart.rbs
if typed $neg/sig > $neg/out 2>&1; then echo "the runtime type checks accepted a wrong result type"; exit 1; fi
grep -q "tier_pct" $neg/out || { echo "negative control failed for another reason:"; head -20 $neg/out; exit 1; }
echo "negative control ok: a wrong result type, at run time"
rm -rf $neg
