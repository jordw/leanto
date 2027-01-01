#!/bin/bash
# A type of a module that is no model's has a class in each file that uses it, in Python, Ruby and Java. A map of one file's objects, which
# that file has checked and so marked, is still no map of the other file's.
#   bash tests/genout/one-type-two-files.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/one-type"; rm -rf "$d"; mkdir -p "$d"/{Paid,Owed}
fail() { echo "FAIL: $1"; cat "$d/log"; exit 1; }
export LEANTO_GEN_CACHE_DIR="$d/cache"
cat > "$d/Common.lean" <<'L'
namespace Common
inductive Pay where
  | plus (n : Nat)
  | minus (n : Nat)
end Common
L
for m in Paid Owed; do cat > "$d/$m/Api.lean" <<L
import Leanto
import Common
namespace $m
open Common
@[leanto] def make (n : Nat) : Leanto.Map String Pay := Leanto.Map.ofList [("a", .plus n)]
@[leanto] def sum (m : Leanto.Map String Pay) : Int := m.toList.foldl (fun (t : Int) p => match p.2 with | .plus n => t + n | .minus n => t - n) 0
end $m
L
done
cp lean-toolchain "$d/"; python tests/projects/make.py "$d" /work
cd "$d"
printf '\n[[lean_lib]]\nname = "Common"\n' >> "$d/lakefile.toml"
lake build -q leanto/leanto Paid Owed > log 2>&1 || fail "lake build"
for m in Paid Owed; do
  lake env /work/.lake/build/bin/leanto gen $m.Api --to py --out gen/py --to rb --out gen/rb --to java --out gen/java > log 2>&1 || fail "$m"
done
cat > a.py <<'L'
import sys
sys.path.insert(0, "gen")
from py.paid import api as paid
from py.owed import api as owed
m = paid.make(4)
for _ in range(2):
    assert paid.sum(m) == 4
    try:
        owed.sum(m)
    except (TypeError, ValueError):
        continue
    raise SystemExit("Python: a map of the other file's objects is taken")
L
cat > a.rb <<'L'
require_relative "gen/rb/paid/api"
require_relative "gen/rb/owed/api"
m = Paid::Api.make(4)
2.times do
  raise "sum" unless Paid::Api.sum(m) == 4
  taken = begin
    Owed::Api.sum(m)
    true
  rescue ArgumentError, TypeError
    false
  end
  abort "Ruby: a map of the other file's objects is taken" if taken
end
L
cat > A.java <<'L'
import java.math.BigInteger;
class A {
  @SuppressWarnings({"unchecked", "rawtypes"})
  public static void main(String[] a) {
    leanto.Rt.Map m = paid.Api.make(BigInteger.valueOf(4));
    for (int i = 0; i < 2; i++) {
      if (!paid.Api.sum(m).equals(BigInteger.valueOf(4))) throw new AssertionError();
      try { owed.Api.sum(m); } catch (ClassCastException | IllegalArgumentException e) { continue; }
      throw new AssertionError("Java: a map of the other file's objects is taken");
    }
  }
}
L
python a.py > log 2>&1 || fail "Python"
ruby a.rb > log 2>&1 || fail "Ruby"
{ javac -nowarn -d out A.java $(find gen/java -name '*.java') && java -cp out A; } > log 2>&1 || fail "Java"
echo "genout one type in two files: passed"
