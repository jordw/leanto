#!/usr/bin/env bash
# The proofs of a gen, kept (gen --certificate) and checked by others than Lean's kernel (leanto verify --independent), in all six
# languages; and what those refuse.
set -euo pipefail
base="${1:?usage: bash tests/genout/certificate.sh <scratch> refused|ts|rs|go|py|rb|java}"; part="${2:?}"
. tests/lanes/lib.sh
d="$base/genout-certificate-$part"; rm -rf "$d"; mkdir -p "$d"
fail() { echo "FAIL: $*" >&2; exit 1; }
M=tests.fixtures.small.Fixtures.Models.B.Api
run() { (cd dev && env -u LEANTO_KERNEL LEANTO_GEN_CACHE=0 lake exe leanto --root .. "$@"); }
if [ "$part" = refused ]; then
  (cd dev && lake env lean --run ../tests/fixtures/small/Independent.lean "$d/x")
  for n in 0 1 55 56 63 64 65 1000; do
    head -c $n Leanto/Cli/Gen.lean > "$d/f$n"
  done
  cp CHANGELOG.md "$d/frt"
  for f in "$d"/f*; do
    [ "$(cd dev && lake env lean --run ../tests/fixtures/small/Independent.lean sha256 "$f")" = "$(sha256sum "$f" | cut -d' ' -f1)" ] || fail "the SHA-256 of $f"
  done
  if (cd dev && LEANTO_KERNEL=skip lake exe leanto --root .. gen $M --to py --out "$d/s" --certificate "$d/sc") > "$d/s.log" 2>&1; then fail "a certificate of proofs that the kernel didn't check"; fi
  [ ! -e "$d/sc" ] || fail "a refused gen wrote a certificate"
  echo "certificate: what isn't proved is refused"; exit 0
fi
run gen $M --to $part --out "$d/out" --certificate "$d/cert" > "$d/gen.log" 2>&1 || { cat "$d/gen.log"; exit 1; }
[ -s "$d/cert/LeantoCert.olean" ] || fail "no proofs"
edit="$d/check.py"
cat > "$edit" <<'P'
import hashlib, json, pathlib, sys
d, l = pathlib.Path(sys.argv[1]), sys.argv[2]
c = json.loads((d / "cert/certificate.json").read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert c["proofs"]["sha256"] == sha(d / "cert" / c["proofs"]["path"]), "the proofs"
assert c["files"] and all(f["sha256"] == sha(d / "out" / f["path"]) for f in c["files"]), "a file"
have = {str(p.relative_to(d / "out")) for p in (d / "out").rglob("*") if p.is_file()} - {".leanto-files"}
assert have == {f["path"] for f in c["files"]}, have
assert c["kernel"] is True and l in c["options"], c
olean = lambda m: pathlib.Path("/work/.lake/build/lib/lean") / (m.replace(".", "/") + ".olean")
assert any(m.endswith(("Ast", "Syntax")) for m in c["trusted"][l]) and any("Model" in m for m in c["trusted"][l]), c["trusted"]
# (what the theorems are in terms of is there too)
assert {"Leanto.Core.Core", "Leanto.Verification.JS", "Leanto.Verification.ToJS"} <= set(c["trusted"][l]), c["trusted"]
assert all(h == sha(olean(m)) for m, h in c["trusted"][l].items()), "a model or a printer"
assert list(c["theorems"]) == [l] and len(c["theorems"][l]) >= 2, c["theorems"]
P
python3 "$edit" "$d" $part 2> "$d/py.log" || python "$edit" "$d" $part || fail "certificate.json"
run verify $M --to $part --out "$d/out" --independent > "$d/verify.log" 2>&1 || { tail -5 "$d/verify.log"; fail "$part isn't accepted"; }
grep -q "con-ron and nanoda.* accept" "$d/verify.log" || fail "verify doesn't say who checked"
echo "certificate: $part: $(grep -o 'accept the .*' "$d/verify.log")"
