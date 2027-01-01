#!/usr/bin/env bash
# Types that are no model's (of a module without a folder, or Lean's own), which each model's file declares for itself. A model that has to do
# with those of one other model's file takes them from there, also where one is in another or is called by an `abbrev`, and compiles in every
# language. One that has to do with two files' is refused by name.
#   bash tests/genout/helper-types.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/helper-types"; rm -rf "$d"; mkdir -p "$d"/{Mark,Label,Uses,Short,Both}
fail() { echo "FAIL: $1"; cat "$d/log"; exit 1; }
export LEANTO_GEN_CACHE_DIR="$d/cache"
cat > "$d/Common.lean" <<'L'
namespace Common
structure Inner where
  n : Nat
  s : String
structure Outer where
  inner : Inner
  k : Nat
abbrev Choice := Sum Nat String
end Common
L
for m in Mark Label; do cat > "$d/$m/Api.lean" <<L
import Leanto
import Common
namespace $m
@[leanto] structure T where
  o : Common.Outer
  on : Common.Choice
@[leanto] def make (n : Nat) : T := ⟨⟨⟨n, "x"⟩, n⟩, .inl n⟩
end $m
L
done
cat > "$d/Uses/Api.lean" <<'L'
import Mark.Api
import Label.Api
namespace Uses
@[leanto] def bump (m : Mark.T) : Mark.T := { m with o := ⟨⟨m.o.inner.n + 5, m.o.inner.s ++ "!"⟩, m.o.k⟩ }
@[leanto] def read (m : Mark.T) : Nat := m.o.inner.n
end Uses
L
cat > "$d/Short/Api.lean" <<'L'
import Mark.Api
namespace Short
@[leanto] def again (m : Mark.T) : Mark.T := { m with on := match m.on with | .inl n => .inl (n + 1) | .inr s => .inr (s ++ "!") }
inductive Rose (α : Type) where
  | node (value : α) (kids : List (Rose α))
abbrev RN := Rose Nat
@[leanto] def tree (n : Nat) : Rose RN := .node (.node n []) [.node (.node 1 [.node n []]) []]
@[leanto] def top (r : Rose (Rose Nat)) : Nat := match r with | .node (.node v _) ks => v + ks.length
end Short
L
mkdir -p "$d"/{Pass,Named}
cat > "$d/Named/Api.lean" <<'L'
import Mark.Api
namespace Named
@[leanto] def sum (m : Mark.T) : Nat := match m.on with | .inl n => n | .inr s => s.length
end Named
L
cat > "$d/Pass/Api.lean" <<'L'
import Mark.Api
import Label.Api
namespace Pass
@[leanto] def bump (m : Mark.T) : Mark.T := { m with o := ⟨⟨m.o.inner.n + 5, m.o.inner.s⟩, m.o.k⟩ }
@[leanto] def pass (m : Label.T) : Label.T := m
end Pass
L
cat > "$d/Both/Api.lean" <<'L'
import Mark.Api
import Label.Api
namespace Both
@[leanto] def move (m : Mark.T) : Label.T := ⟨m.o, m.on⟩
end Both
L
cp lean-toolchain "$d/"; python tests/projects/make.py "$d" /work
cd "$d"; printf '\n[[lean_lib]]\nname = "Common"\n' >> lakefile.toml
lake build -q leanto/leanto Mark Label Uses Short Both Pass Named > log 2>&1 || fail "lake build"
one() {
  local l=$1 m
  for m in Mark Label Uses Short; do lake env /work/.lake/build/bin/leanto gen $m.Api --to $l --out gen/$l --compile > log 2>&1 || fail "$l: $m"; done
  if lake env /work/.lake/build/bin/leanto gen Both.Api --to $l --out gen/$l --compile > log 2>&1; then [ $l = ts ] || fail "$l: two files' types are taken for one"
  else [ $l != ts ] && grep -q "has to do with those of Label.Api and Mark.Api" log || fail "$l: it doesn't say why"; fi
  # (Rust's functions don't look into what they only pass on: refused, or code that compiles)
  lake env /work/.lake/build/bin/leanto gen Pass.Api --to $l --out gen/$l --compile > log 2>&1 || grep -q "has to do with those of Label.Api and Mark.Api" log || fail "$l: passed on"
}
for l in ts py rb go java rs; do one $l; done
# a function called as such a type is, in the one language where it is
if lake env /work/.lake/build/bin/leanto gen Named.Api --to go --out gen/go --compile > log 2>&1; then fail "go: a function and a type are both Sum"; fi
grep -q "Named.sum: it would be called Sum in Go, as the type .Sum. is" log || fail "go: it doesn't say that sum is called as the type is"
lake env /work/.lake/build/bin/leanto gen Named.Api --to ts --out gen/ts --to py --out gen/py --to rb --out gen/rb --to java --out gen/java --to rs --out gen/rs --compile > log 2>&1 || fail "a function called sum"
echo "genout helper types: passed"
