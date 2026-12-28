#!/usr/bin/env bash
# Three models with a type of one name, two of them of names that begin alike: messages and comments call each type as it is, and names, texts
# and comments of the user's that look like what gen calls the types inside stay.
#   bash tests/genout/names-apart.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/names-apart"; rm -rf "$d"; mkdir -p "$d"/{Shop,ShopAdmin,Site}
fail() { echo "FAIL: $1"; cat "$d/log"; exit 1; }
export LEANTO_GEN_CACHE_DIR="$d/cache"
for m in Shop ShopAdmin; do cat > "$d/$m/Api.lean" <<E2
import Leanto
namespace $m
@[leanto] structure Page where
  n : Nat
@[leanto] def page (n : Nat) : Page := ⟨n⟩
end $m
E2
done
cat > "$d/Site/Api.lean" <<'E2'
import Shop.Api
import ShopAdmin.Api
namespace Site
@[leanto] structure Page where
  left : Shop.Page
  right : ShopAdmin.Page
@[leanto] structure MyPageOfShops where
  q : Shop.Page
  pageOfShop : Nat
@[leanto] structure PageOfShop where
  q : Shop.Page
/-- `PageOfShop` is not the PageOfShopAdmin. -/
@[leanto] def both (p : Shop.Page) (q : ShopAdmin.Page) (o : PageOfShop) : Page := ⟨⟨p.n + o.q.n⟩, q⟩
@[leanto] def say (m : MyPageOfShops) (p : Page) : String := s!"PageOfShop {m.q.n + m.pageOfShop} MyPageOfShops {p.right.n}"
end Site
E2
cp lean-toolchain "$d/"; python tests/projects/make.py "$d" /work
cd "$d"; lake build -q leanto/leanto Shop ShopAdmin Site > log 2>&1 || fail "lake build"
for l in ts py rb go java rs; do
  for m in Shop ShopAdmin Site; do lake env /work/.lake/build/bin/leanto gen $m.Api --to $l --out "gen/$l" --compile > log 2>&1 || fail "$l: $m"; done
  find "gen/$l" -type f -ipath '*site*' -exec cat {} + > log
  for w in MyPageOfShops 'PageOfShop ' 'PageOfShop. is not the PageOfShopAdmin'; do grep -q -- "$w" log || fail "$l: $w is gone"; done
  ! grep -qE 'PageAdmin|Q[0-9]{12}Z|q_?[0-9]{12}_?z' log || fail "$l: a name that no type has"
done
echo "genout names-apart: passed"
