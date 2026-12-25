#!/bin/bash
# A constructor with the name of another model's type, which is in its fields too: each language's file compiles, answers as Lean does,
# and takes neither for the other (tests/fixtures/small/Fixtures/Models/CtorUses, CtorParts).
#   bash tests/genout/ctor-names.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/ctor-names"; rm -rf "$d"; mkdir -p "$d"
P=tests.fixtures.small.Fixtures.Models; D=tests/fixtures/small
dev_build $P.CtorUses.Api
for m in CtorParts CtorUses; do
  leanto gen $P.$m.Api --to ts --out "$d/ts" --to py --out "$d/py" --to rb --out "$d/rb" --to java --out "$d/java" \
    --to go --out "$d/go" --to rs --out "$d/rs" --module names --crate-name names > "$d/log" 2>&1 || { cat "$d/log"; exit 1; }
done
# (the expected answers are Lean's)
cat > "$d/Answers.lean" <<L
import $P.CtorUses.Api
open Small.Fixtures.Models.CtorUses
#eval IO.println s!"{total (make 5)} {total (.bag ⟨[2, 3]⟩ [.item ⟨7⟩, make 2])} {crossed (swap 4)} {crossed (swap 5)} {named ⟨3⟩}"
L
(cd dev && lake env lean "$d/Answers.lean") > "$d/lean.txt"

echo '{"type":"module"}' > "$d/package.json"
cat > "$d/main.mts" <<'M'
import { crossed, make, named, swap, total } from "./ts/tests/fixtures/small/Fixtures/Models/CtorUses/Api.ts";
const t = total({ tag: "bag", b: { ids: [2n, 3n] }, kids: [{ tag: "item", x: { id: 7n } }, make(2n)] });
console.log(`${total(make(5n))} ${t} ${crossed(swap(4n))} ${crossed(swap(5n))} ${named({ id: 3n })}`);
M
node "$d/main.mts" > "$d/ts.txt"
cat > "$d/main.py" <<'M'
import sys
sys.path.insert(0, sys.argv[1])
from py.tests.fixtures.small.fixtures.models.ctor_parts import api as parts
from py.tests.fixtures.small.fixtures.models.ctor_uses import api as uses
t = uses.total(uses.TreeBag(parts.Bag((2, 3)), (uses.TreeItem(parts.Item(7)), uses.make(2))))
print(uses.total(uses.make(5)), t, uses.crossed(uses.swap(4)), uses.crossed(uses.swap(5)), uses.named(parts.Item(3)))
M
python "$d/main.py" "$d" > "$d/py.txt"
cat > "$d/main.rb" <<'M'
require_relative "rb/tests/fixtures/small/fixtures/models/ctor_uses/api"
Parts = Tests::Fixtures::Small::Fixtures::Models::CtorParts::Api
Uses = Tests::Fixtures::Small::Fixtures::Models::CtorUses::Api
seven = Uses::Tree::Item.new(Parts::Item.new(7))
t = Uses.total(Uses::Tree::Bag.new(Parts::Bag.new([2, 3]), [seven, Uses.make(2)]))
puts "#{Uses.total(Uses.make(5))} #{t} #{Uses.crossed(Uses.swap(4))} #{Uses.crossed(Uses.swap(5))} #{Uses.named(Parts::Item.new(3))}"
# a constructor is not the type of its name, nor the other way around
[-> { Uses::Tree::Item.new(seven) }, -> { Uses.total(Parts::Item.new(7)) }, -> { Uses.crossed(seven) }].each do |f|
  f.call
  abort "a value of another type was taken"
rescue ArgumentError
  nil
end
M
ruby -w "$d/main.rb" > "$d/rb.txt"
cat > "$d/Main.java" <<'M'
import java.math.BigInteger;
import leanto.Rt.Array;
import tests.fixtures.small.fixtures.models.ctoruses.Api;
public class Main {
  static BigInteger n(long x) { return BigInteger.valueOf(x); }
  public static void main(String[] a) {
    var seven = new Api.Tree.Item(new tests.fixtures.small.fixtures.models.ctorparts.Api.Item(n(7)));
    var t = Api.total(new Api.Tree.Bag(new tests.fixtures.small.fixtures.models.ctorparts.Api.Bag(Array.of(n(2), n(3))), Array.of(seven, Api.make(n(2)))));
    System.out.println(Api.total(Api.make(n(5))) + " " + t + " " + Api.crossed(Api.swap(n(4))) + " " + Api.crossed(Api.swap(n(5))) + " "
      + Api.named(new tests.fixtures.small.fixtures.models.ctorparts.Api.Item(n(3))));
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
	"names/rt"
	parts "names/tests/fixtures/small/fixtures/models/ctorparts/api"
	uses "names/tests/fixtures/small/fixtures/models/ctoruses/api"
)

func main() {
	n := rt.NatOf
	t := uses.Total(uses.TreeBag{B: parts.Bag{Ids: []rt.Nat{n(2), n(3)}}, Kids: []uses.Tree{uses.TreeItem{X: parts.Item{Id: n(7)}}, uses.Make(n(2))}})
	fmt.Println(uses.Total(uses.Make(n(5))), t, uses.Crossed(uses.Swap(n(4))), uses.Crossed(uses.Swap(n(5))), uses.Named(parts.Item{Id: n(3)}))
}
M
(cd "$d/go" && go vet ./... && go run ./try) > "$d/go.txt"
mkdir -p "$d/rs/examples"
cat > "$d/rs/examples/try.rs" <<'M'
use names::rt::Nat;
use names::tests::fixtures::small::fixtures::models::{ctor_parts::api as parts, ctor_uses::api::*};
fn main() {
    let n = |n: u64| Nat::from(n);
    let two = Tree::Bag { b: parts::Bag { ids: vec![n(2), n(3)].into() }, kids: vec![Tree::Item { x: parts::Item { id: n(7) } }, make(n(2))].into() };
    println!("{} {} {} {} {}", total(&make(n(5))), total(&two), crossed(&swap(n(4))), crossed(&swap(n(5))), named(&parts::Item { id: n(3) }));
}
M
(cd "$d/rs" && cargo clippy -q --color never -- -D warnings && cargo run -q --color never --example try) > "$d/rs.txt"
for l in ts py rb java go rs; do diff "$d/lean.txt" "$d/$l.txt" || { echo "FAIL: $l"; exit 1; }; done
echo "genout ctor names: passed"
