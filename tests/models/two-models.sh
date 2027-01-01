#!/usr/bin/env bash
# A model whose exported function has no docstring, used by another: with proofs its file has a comment that without them it hasn't
# (Leanto/Cli/SameCode.lean). `models update` and `check` take it, in all six languages; and `update --without-proofs` writes both
# models' code while a proof is broken, and nothing else.
#   bash tests/models/two-models.sh <scratch>   (lane models)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/two-models"; rm -rf "$d"; mkdir -p "$d/Accounts" "$d/Transfers"
export LEANTO_GEN_CACHE_DIR="$d/cache"
fail() { echo "FAIL: $1"; cat "$d/log"; exit 1; }
cp lean-toolchain "$d/"
cat > "$d/lakefile.toml" <<'T'
name = "two"
defaultTargets = ["Accounts"]
[[require]]
name = "leanto"
path = "/work"
[[lean_lib]]
name = "Accounts"
globs = ["Accounts.+"]
[[lean_lib]]
name = "Transfers"
globs = ["Transfers.+"]
T
{ echo "[out]"; for l in ts py rb go java rs; do echo "$l = \"gen/$l\""; done; echo "[defaults]"; echo 'targets = ["ts", "py", "rb", "go", "java", "rs"]'; } > "$d/leanto.toml"
cat > "$d/Accounts/Api.lean" <<'L'
import Leanto
namespace Accounts
structure Account where
  owner : String
  cents : Nat
@[leanto] def deposit (a : Account) (n : Nat) : Account := { a with cents := a.cents + n }
@[leanto] def total (as : List Account) : Nat := as.foldl (fun t a => t + a.cents) 0
/-- With a docstring. -/
@[leanto] def next (n : Nat) : Nat := n + 1
end Accounts
L
cat > "$d/Accounts/Spec.lean" <<'L'
import Accounts.Api
namespace Accounts.Spec
def deposited : Prop := ∀ a n, (deposit a n).cents = a.cents + n
def totalNil : Prop := total [] = 0
def nextGrows : Prop := ∀ n, n < next n
end Accounts.Spec
L
cat > "$d/Accounts/Proof.lean" <<'L'
import Accounts.Spec
theorem Accounts.deposited : Accounts.Spec.deposited := fun _ _ => rfl
theorem Accounts.totalNil : Accounts.Spec.totalNil := rfl
theorem Accounts.nextGrows : Accounts.Spec.nextGrows := fun n => Nat.lt_succ_self n
L
cat > "$d/Transfers/Api.lean" <<'L'
import Accounts.Api
namespace Transfers
open Accounts
@[leanto] def move (a b : Account) (n : Nat) : Nat := next (total [a, deposit b n])
end Transfers
L
cat > "$d/Transfers/Spec.lean" <<'L'
import Transfers.Api
def Transfers.Spec.moves : Prop := ∀ a b n, 0 < move a b n
L
cat > "$d/Transfers/Proof.lean" <<'L'
import Transfers.Spec
theorem Transfers.moves : Transfers.Spec.moves := fun _ _ _ => Nat.succ_pos _
L
m() { (cd "$d" && lake exe leanto models "$@") > "$d/log" 2>&1; }
m update || fail "models update"
grep -q "Contract:" "$d/gen/ts/Accounts/Api.ts" || fail "the first model's file has no contract"
m check || fail "models check"
cp -r "$d/gen" "$d/before"; cksum "$d"/*/schema.json > "$d/schemas"
echo 'theorem Accounts.wrong : (1 : Nat) = 2 := rfl' >> "$d/Accounts/Proof.lean"
sed -i 's/as.foldl (fun t a => t + a.cents) 0/as.foldl (fun t a => t + a.cents) 1/' "$d/Accounts/Api.lean"
if m update; then fail "update took a broken proof"; fi
diff -r "$d/gen" "$d/before" > "$d/log" || fail "a refused update wrote files"
m update --without-proofs || fail "update --without-proofs"
tail -n 1 "$d/log" | grep -q "no spec or proof was checked" || fail "the last line doesn't say that proofs weren't checked"
for f in ts/Accounts/Api.ts py/accounts/api.py rb/accounts/api.rb go/accounts/api/api.go java/accounts/Api.java rs/src/accounts/api.rs; do
  ! cmp -s "$d/gen/$f" "$d/before/$f" || fail "$f wasn't written again"
done
! grep -rq "Contract:" "$d/gen" || fail "code of no proof has a contract"
cksum "$d"/*/schema.json | cmp - "$d/schemas" || fail "a schema was written"
m update --without-proofs Transfers || fail "one model, and what it uses"
grep -q "model Accounts" "$d/log" || fail "the model that it uses wasn't generated"
rm "$d/Accounts/Spec.lean" "$d/Accounts/Proof.lean"
m update --without-proofs Accounts || fail "update --without-proofs, where there are no specs yet"
if m update Accounts; then fail "update took a model without specs"; fi
echo "models: two models: passed"
