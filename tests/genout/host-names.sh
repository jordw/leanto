#!/bin/bash
# A model that uses another's types, which have names of the hosts' own (`Box`, `Integer`, `Final`) and lists, in fields
# that are called as their types are: each language's file compiles and answers as Lean does (tests/fixtures/small/Fixtures/Models/HostNames, HostNamesUsed).
#   bash tests/genout/host-names.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/host-names"; rm -rf "$d"; mkdir -p "$d"
P=tests.fixtures.small.Fixtures.Models
dev_build $P.HostNamesUsed.Api
for m in HostNames HostNamesUsed; do
  leanto gen $P.$m.Api --to ts --out "$d/ts" --to py --out "$d/py" --to rb --out "$d/rb" --to java --out "$d/java" \
    --to go --out "$d/go" --to rs --out "$d/rs" --module names --crate-name names > "$d/log" 2>&1 || { cat "$d/log"; exit 1; }
done
# (the expected answer is Lean's)
printf 'import %s.HostNamesUsed.Api\nopen Small.Fixtures.Models.HostNamesUsed\n#eval sum 4\n' $P > "$d/Answer.lean"
(cd dev && lake env lean "$d/Answer.lean") > "$d/lean.txt"

echo '{"type":"module"}' > "$d/package.json"
echo 'import { sum } from "./ts/tests/fixtures/small/Fixtures/Models/HostNamesUsed/Api.ts"; console.log(`${sum(4n)}`);' > "$d/main.mts"
node "$d/main.mts" > "$d/ts.txt"
(cd "$d/py" && mypy --strict . > "$d/log" 2>&1) || { cat "$d/log"; exit 1; }
(cd "$d" && python -c 'from py.tests.fixtures.small.fixtures.models.host_names_used.api import sum; print(sum(4))') > "$d/py.txt"
ruby -w -e 'require ARGV[0]; A = Tests::Fixtures::Small::Fixtures::Models::HostNamesUsed::Api; puts A.sum(4)' \
  "$d/rb/tests/fixtures/small/fixtures/models/host_names_used/api.rb" > "$d/rb.txt"
cat > "$d/Main.java" <<'M'
import tests.fixtures.small.fixtures.models.hostnamesused.Api;
public class Main { public static void main(String[] a) { System.out.println(Api.sum(java.math.BigInteger.valueOf(4))); } }
M
mkdir -p "$d/classes"; javac -Xlint:all -Werror -d "$d/classes" "$d/Main.java" $(find "$d/java" -name '*.java')
java -cp "$d/classes" Main > "$d/java.txt"
mkdir -p "$d/go/try"
cat > "$d/go/try/main.go" <<'M'
package main

import (
	"fmt"
	"names/rt"
	"names/tests/fixtures/small/fixtures/models/hostnamesused/api"
)

func main() { fmt.Println(api.Sum(rt.NatOf(4))) }
M
(cd "$d/go" && go vet ./... && go run ./try) > "$d/go.txt"
mkdir -p "$d/rs/examples"
cat > "$d/rs/examples/try.rs" <<'M'
use names::tests::fixtures::small::fixtures::models::host_names_used::api::sum;
fn main() {
    println!("{}", sum(names::rt::Nat::from(4u64)));
}
M
(cd "$d/rs" && cargo clippy -q --color never -- -D warnings && cargo run -q --color never --example try) > "$d/rs.txt"
for l in ts py rb java go rs; do diff "$d/lean.txt" "$d/$l.txt" || { echo "FAIL: $l"; exit 1; }; done
echo "genout host names: passed"
