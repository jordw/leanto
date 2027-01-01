#!/usr/bin/env bash
# Two models each have an Except in a field: a third passes it from the one's type to the other's. There is one Except for all of them, in a file of
# its own (in TypeScript the types are one as they are), whichever model is generated first, and the languages' compilers take it.
#   bash tests/genout/two-excepts.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/two-excepts"; rm -rf "$d"; mkdir -p "$d"/{One,Two,Both}
fail() { echo "FAIL: $1"; cat "$d/log"; exit 1; }
export LEANTO_GEN_CACHE_DIR="$d/cache"
for m in One Two; do cat > "$d/$m/Api.lean" <<E2
import Leanto
namespace $m
@[leanto] structure Held where
  kind : Except Nat Char
@[leanto] def held (n : Nat) : Held := ⟨.error n⟩
end $m
E2
done
cat > "$d/Both/Api.lean" <<'E2'
import One.Api
import Two.Api
namespace Both
@[leanto] def first (a : One.Held) : Nat := match a.kind with | .error n => n | .ok c => c.toNat
@[leanto] def move (a : One.Held) : Two.Held := ⟨a.kind⟩
end Both
E2
cp lean-toolchain "$d/"; python tests/projects/make.py "$d" /work
cd "$d"; lake build -q leanto/leanto One Two Both > log 2>&1 || fail "lake build"
gen() { lake env /work/.lake/build/bin/leanto gen "$@" > log 2>&1; }
one() {
  local l=$1 n
  for m in One Two; do gen $m.Api --to $l --out "gen/$l" || fail "$l: $m"; done
  gen Both.Api --to $l --out "gen/$l" --compile || fail "$l"
  n=$(find "gen/$l" -type f -ipath '*leanto/*result*' ! -name '*.rbs' | wc -l)
  [ "$n" = "$([ $l = ts ] && echo 0 || echo 1)" ] || { find "gen/$l" -type f; fail "$l: $n files with Except"; }
  # (written again, nothing changes)
  cp -r "gen/$l" "before-$l"; gen One.Api --to $l --out "gen/$l" || fail "$l: again"
  diff -r "before-$l" "gen/$l" || fail "$l: another gen changes what is there"
}
for l in ts py rb go java rs; do one $l; done
# (--package is for the models' files: what all share is where the runtime is)
for m in One Two; do gen $m.Api --to java --package com.acme.x --out gen/acme || fail "java: --package: $m"; done
gen Both.Api --to java --package com.acme.x --out gen/acme --compile || fail "java: --package"
[ -f gen/acme/leanto/Result.java ] && [ -f gen/acme/leanto/Rt.java ] || { find gen/acme -type f; fail "java: --package: leanto.Result is elsewhere"; }
# (leanto's own is outside of a namespace)
for m in One Two Both; do gen $m.Api --to rb --rb-namespace Shop::Logic --out gen/named --compile || fail "rb: in a namespace"; done
ruby -I gen/named -e 'require "both/api"
  held = Shop::Logic::One::Api.one_held(7)
  moved = Shop::Logic::Both::Api.move(held)
  raise "not one type" unless moved.is_a?(Shop::Logic::Two::Api::Held) && moved.kind.is_a?(Leanto::Result::Except::Error) && moved.kind.equal?(held.kind)' || fail "rb: in a namespace, run"
echo "genout two-excepts: passed"
