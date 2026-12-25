#!/bin/bash
# A type whose parameter no field has a value of, at a type of the user's own that nothing else mentions: that one is declared too, and
# each language's own checker accepts the file. A list there, which the host has as an array, has no value to convert
# (tests/fixtures/machine/UnusedParameter.lean). Rust has no such type.
#   bash tests/genout/unused-parameter.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/unused-parameter"; rm -rf "$d"; mkdir -p "$d"
M=tests.fixtures.machine.UnusedParameter
dev_build $M
leanto gen $M --to ts --out "$d/ts" --to py --out "$d/py" --to rb --out "$d/rb" --to java --out "$d/java" --to go --out "$d/go" \
  --module unused > "$d/log" 2>&1 || { cat "$d/log"; exit 1; }
# (the expected answers are Lean's)
cat > "$d/Answers.lean" <<L
import $M
open Fixtures.UnusedParameter
#eval IO.println s!"{(next ⟨4⟩).n} {size (.node [.leaf, .leaf])} {(swap ⟨⟨1⟩, ⟨2⟩⟩).a.n} {(bags ⟨3⟩ ⟨4⟩).n} {arrays ⟨5⟩ ⟨6⟩}"
L
(cd dev && lake env lean "$d/Answers.lean") > "$d/lean.txt"

(cd "$d/ts" && tsc --noEmit --strict --noUnusedLocals --target es2022 --module nodenext --moduleResolution nodenext \
  --allowImportingTsExtensions tests/fixtures/machine/UnusedParameter.ts)
echo '{"type":"module"}' > "$d/package.json"
cat > "$d/main.mts" <<'M'
import { arrays, bags, next, size, swap } from "./ts/tests/fixtures/machine/UnusedParameter.ts";
const s = size({ tag: "node", kids: [{ tag: "leaf" }, { tag: "leaf" }] });
console.log(`${next({ n: 4n }).n} ${s} ${swap({ a: { n: 1n }, b: { n: 2n } }).a.n} ${bags({ n: 3n }, { n: 4n }).n} ${arrays({ n: 5n }, { n: 6n })}`);
M
node "$d/main.mts" > "$d/ts.txt"
(cd "$d/py" && mypy --strict . > "$d/log" 2>&1) || { cat "$d/log"; exit 1; }
cat > "$d/main.py" <<'M'
import sys
sys.path.insert(0, sys.argv[1])
from py.tests.fixtures.machine.unused_parameter import Both, Id, TLeaf, TNode, arrays, bags, next, size, swap
print(next(Id(4)).n, size(TNode((TLeaf(), TLeaf()))), swap(Both(Id(1), Id(2))).a.n, bags(Id(3), Id(4)).n, arrays(Id(5), Id(6)))
M
python "$d/main.py" "$d" > "$d/py.txt"
cat > "$d/main.rb" <<'M'
require_relative "rb/tests/fixtures/machine/unused_parameter"
U = Tests::Fixtures::Machine::UnusedParameter
i = U::Id.method(:new)
s = U.size(U::T::Node.new([U::T::Leaf.new, U::T::Leaf.new]))
puts "#{U.next_(i[4]).n} #{s} #{U.swap(U::Both.new(i[1], i[2])).a.n} #{U.bags(i[3], i[4]).n} #{U.arrays(i[5], i[6])}"
M
ruby -w "$d/main.rb" > "$d/rb.txt"
cat > "$d/Main.java" <<'M'
import java.math.BigInteger;
import leanto.Rt.Array;
import tests.fixtures.machine.UnusedParameter;
import tests.fixtures.machine.UnusedParameter.*;
public class Main {
  static <A> Id<A> i(long x) { return new Id<>(BigInteger.valueOf(x)); }
  public static void main(String[] a) {
    System.out.println(UnusedParameter.next(i(4)).n() + " " + UnusedParameter.size(new T.Node<Color>(Array.of(new T.Leaf<>(), new T.Leaf<>()))) + " "
      + UnusedParameter.swap(new Both(i(1), i(2))).a().n() + " " + UnusedParameter.bags(i(3), i(4)).n() + " " + UnusedParameter.arrays(i(5), i(6)));
  }
}
M
mkdir -p "$d/classes"; javac -Xlint:all -Werror -d "$d/classes" "$d/Main.java" $(find "$d/java" -name '*.java')
java -cp "$d/classes" Main > "$d/java.txt"
mkdir -p "$d/go/try"
cat > "$d/go/try/main.go" <<'M'
package main

import (
	"fmt"
	"unused/rt"
	u "unused/tests/fixtures/machine/unusedparameter"
)

func main() {
	n := rt.NatOf
	s := u.Size(u.TNode[u.Color]{Kids: []u.T[u.Color]{u.TLeaf[u.Color]{}, u.TLeaf[u.Color]{}}})
	b := u.Swap(u.Both{A: u.Id[u.Shape]{N: n(1)}, B: u.Id[[]u.Color]{N: n(2)}})
	fmt.Println(u.Next(u.Id[u.Pt]{N: n(4)}).N, s, b.A.N, u.Bags(u.Id[u.Bag]{N: n(3)}, u.Id[[]rt.Nat]{N: n(4)}).N,
		u.Arrays(u.Id[[]u.Pt]{N: n(5)}, u.Id[[]rt.Nat]{N: n(6)}))
}
M
(cd "$d/go" && go vet ./... && go run ./try) > "$d/go.txt"
for l in ts py rb java go; do diff "$d/lean.txt" "$d/$l.txt" || { echo "FAIL: $l"; exit 1; }; done
! leanto gen $M --to rs --out "$d/rs" > "$d/log" 2>&1 || { echo "FAIL: Rust took a type without a value of its parameter"; exit 1; }
grep -q "no field has a value of its parameter" "$d/log" || { cat "$d/log"; exit 1; }
echo "genout unused parameter: passed"
