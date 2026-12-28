#!/usr/bin/env bash
# Two models each have an Except in a field: a third that uses both types is refused where those are two types, by name and before anything is written;
# in TypeScript they are one, and what is written compiles.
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
for l in ts py rb go java rs; do
  for m in One Two; do gen $m.Api --to $l --out "gen/$l" || fail "$l: $m"; done
  find "gen/$l" -type f | sort > before
  if [ $l = ts ]; then gen Both.Api --to ts --out gen/ts --compile || fail "ts"; continue; fi
  if gen Both.Api --to $l --out "gen/$l"; then fail "$l: two types taken for one"; fi
  grep -q "Both.move: .Except. is a type that no model of yours has" log || fail "$l: it doesn't say why"
  ! grep -q "Both.first: " log || fail "$l: a function that uses one of the two is refused"
  find "gen/$l" -type f | sort | cmp -s - before || fail "$l: a refused gen wrote files"
done
echo "genout two-excepts: passed"
