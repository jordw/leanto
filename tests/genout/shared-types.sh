#!/usr/bin/env bash
# A type of no model, which each model's file declares for itself: what its parameters stand for in one file says nothing of another's
# (Leanto/Backend/TypeParams.lean). And proofs with a name that leanto's own modules have. In a project of its own.
#   bash tests/genout/shared-types.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/shared-types"; rm -rf "$d"; mkdir -p "$d/p/Rv/One" "$d/p/Rv/Two" "$d/p/Rv/Three" "$d/p/Proofs"; config=/work/tests/fixtures/small/config
export LEANTO_GEN_CACHE_DIR="$d/cache"
cp lean-toolchain "$d/p/"
cat > "$d/p/lakefile.toml" <<'T'
name = "shared"
defaultTargets = ["RvShared", "Rv", "Proofs"]
[[require]]
name = "leanto"
path = "/work"
[[lean_lib]]
name = "RvShared"
[[lean_lib]]
name = "Rv"
globs = ["Rv.+"]
[[lean_lib]]
name = "Proofs"
globs = ["Proofs.+"]
T
cat > "$d/p/RvShared.lean" <<'L'
namespace RvShared
structure P (α β : Type) where
  a : α
  oa : Option α
  b : β
  ob : Option β
end RvShared
L
# One uses the first parameter at an option, Two neither, Three the second
cat > "$d/p/Rv/One/Api.lean" <<'L'
import Leanto
import RvShared
namespace Rv.One
open RvShared
@[leanto] def one (p : P (Option Nat) Nat) : Nat := p.a.getD 1 + (p.oa.getD none).getD 2 + p.b + p.ob.getD 3
@[leanto] def next (n : Nat) : Nat := n + 1
end Rv.One
L
cat > "$d/p/Rv/Two/Api.lean" <<'L'
import Rv.One.Api
namespace Rv.Two
open RvShared
@[leanto] def two (p : P Nat Nat) : Nat := One.next (p.a + p.oa.getD 2 + p.b + p.ob.getD 3)
end Rv.Two
L
cat > "$d/p/Rv/Three/Api.lean" <<'L'
import Rv.One.Api
namespace Rv.Three
open RvShared
structure Q (γ : Type) where
  p : P Nat γ
@[leanto] def three (q : Q (Option Nat)) : Nat := One.next (q.p.a + q.p.oa.getD 2 + q.p.b.getD 5 + (q.p.ob.getD none).getD 3)
end Rv.Three
L
cat > "$d/p/Proofs/One.lean" <<'L'
import Rv.One.Api
def Correctness.Runtime.HostTS.max53 : Nat := 7
namespace Rv.One.Spec
/-- The proved: Rv.One.Spec.nextGrows. -/
def nextGrows : Prop := ∀ n, n < next n
end Rv.One.Spec
theorem Rv.One.nextGrows : Rv.One.Spec.nextGrows := by intro n; unfold Rv.One.next; omega
L
(cd "$d/p" && lake build -q)
g() { (cd "$d/p" && lake exe leanto gen "$@") > "$d/log" 2>&1 || { cat "$d/log"; exit 1; }; }
for m in One Two Three; do g Rv.$m.Api $(for l in ts py rb java go rs; do printf -- '--to %s --out %s ' $l "$d/$l"; done); done
# (the types as a host writes them)
cat > "$d/ts/main.ts" <<'M'
import { one } from "./Rv/One/Api.ts";
import { two, type P } from "./Rv/Two/Api.ts";
import { three } from "./Rv/Three/Api.ts";
const p: P<bigint, bigint> = { a: 1n, oa: 5n, b: 10n, ob: null };
console.log(`${one({ a: null, oa: { val: 4n }, b: 10n, ob: null })} ${two(p)} ${three({ p: { a: 1n, oa: null, b: null, ob: { val: null } } })}`);
M
echo '{"type":"module"}' > "$d/ts/package.json"
sed 's#"include".*#"include": ["**/*.ts"]#' $config/tsconfig.json > "$d/ts/tsconfig.json"; cp $config/pyrightconfig.json "$d/py/"
(cd "$d/ts" && tsc -p .)
(cd "$d/py" && pyright > "$d/log" || { cat "$d/log"; exit 1; }; mypy --strict --no-incremental . > "$d/log" || { cat "$d/log"; exit 1; })
(cd "$d/rb" && rbs -I sig validate)
(cd "$d/java" && javac --release 21 -Xlint:all -Werror -d "$d/classes" $(find . -name "*.java"))
cat > "$d/p/Answers.lean" <<'L'
import Rv.Two.Api
import Rv.Three.Api
#eval IO.println s!"{Rv.One.one ⟨none, some (some 4), 10, none⟩} {Rv.Two.two ⟨1, some 5, 10, none⟩} {Rv.Three.three ⟨⟨1, none, none, some none⟩⟩}"
L
diff <(cd "$d/p" && lake env lean Answers.lean) <(node "$d/ts/main.ts")
g Rv.One.Api --to ts --out "$d/proofs" --proofs Proofs.One
grep -rq "proved: Rv.One.Spec.nextGrows" "$d/proofs" || { echo "the contract isn't in the file"; exit 1; }
echo "genout shared types: passed"
