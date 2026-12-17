#!/usr/bin/env bash
# Everything that tests `leanto-small`, on the host: ~10 minutes.
#   Small/check.sh [ts|go|rb|py|java|rust|fixtures ...]
# Each language's check.sh compares the operations and the samples with Lean's
# own answers; `fixtures` generates Small/Fixtures in all six languages, two
# modules into one directory, and compiles them. bin/test does not run this.
set -uo pipefail
cd "$(dirname "$0")/.."
out=.lake/small-check; mkdir -p $out; bad=0
fixtures() {
  rm -rf $out/gen
  bin/dev --dev bash -c '
    set -e; lake build -q leanto-small Small.Fixtures.NegativeJson Small.Fixtures.Pricing Small.Fixtures.Names
    bin=/work/.lake/build/bin/leanto-small; out=/work/.lake/small-check/gen
    for l in ts py rb go java rs; do
      for m in NegativeJson Pricing NegativeJson; do lake env $bin gen Small.Fixtures.$m --to $l --out $out/$l; done
      [ "$(grep -c "Small.Fixtures.NegativeJson" $out/$l/.leanto-files)" -gt 1 ] && grep -q "Small.Fixtures.Pricing" $out/$l/.leanto-files
      lake env $bin gen Small.Fixtures.Names --to $l --out $out/names_$l --no-codecs
    done' || return 1
  bin/dev bash -c '
    set -e; cd .lake/small-check/gen
    for p in "" names_; do
      (cd ${p}ts; echo "{\"type\":\"module\"}" > package.json; sed "s#\"include\".*#\"include\": [\"**/*.ts\"]#" /work/tests/ts/tsconfig.json > tsconfig.json; tsc -p .)
      (cd ${p}py; echo "{\"typeCheckingMode\":\"strict\",\"include\":[\".\"]}" > pyrightconfig.json; timeout 120 pyright; timeout 120 mypy --strict .)
      (cd ${p}rb; for f in $(find . -name "*.rb"); do o=$(ruby -w -e "require \"$f\"" 2>&1); [ -z "$o" ] || { echo "$o"; exit 1; }; done)
      (cd ${p}go; go vet ./...)
      (cd ${p}java; javac --release 21 -Xlint:all -Werror -d /tmp/${p}cls $(find . -name "*.java"))
      (cd ${p}rs; CARGO_TARGET_DIR=/work/.lake/rs-target RUSTFLAGS="-D warnings" cargo check -q)
    done'
}
for l in ${@:-ts go rb py java rust fixtures}; do
  if [ $l = fixtures ]; then fixtures > $out/$l.log 2>&1; else bash Small/$l/check.sh > $out/$l.log 2>&1; fi
  if [ $? = 0 ]; then echo "ok    $l"; else echo "FAIL  $l ($out/$l.log)"; tail -5 $out/$l.log; bad=1; fi
done
exit $bad
