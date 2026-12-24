#!/usr/bin/env bash
# A fixture that says all of its answers itself, in a function `report : Nat → String`: in each language that text is Lean's.
# The hosts, that are the same for each such fixture, are written here; host-run.sh runs them.
#   bash tests/fixtures/small/Fixtures/report-run.sh <name> <module> <Answers module> <gen root> [prefix]
set -euo pipefail
name="${1:?usage: report-run.sh <name> <module> <Answers module> <gen root> [prefix]}"
module="${2:?}"; answers="${3:?}"; gen="${4:?}"; pre="${5:-}"
h="$(mktemp -d "${TMPDIR:-/tmp}/report-$name.XXXXXX")"; trap 'rm -rf "$h"' EXIT
last="${module##*.}"; path="${module//.//}"
snake() { sed 's/\([a-z0-9]\)\([A-Z]\)/\1_\2/g' <<< "$1" | tr '[:upper:]' '[:lower:]'; }
ns="0 1 2 3 4 5 6 200 201 256"; list="${ns// /, }"
cat > "$h/main.ts" <<EOF
import { report } from "./$path.ts";
for (const n of [${list//,/n,}n]) console.log(report(n));
EOF
cat > "$h/main.py" <<EOF
from genpy.$(snake "$module") import report
for n in [$list]:
    print(report(n))
EOF
rbmod="$(sed 's/\(^\|\.\)\([a-z]\)/::\u\2/g; s/\./::/g; s/^:://' <<< "$module")"
cat > "$h/main.rb" <<EOF
require_relative "$(snake "$path")"
[$list].each { |n| puts $rbmod.report(n) }
EOF
cat > "$h/main.go" <<EOF
package main

import (
	"fmt"

	"leanto.gen/rt"
	m "leanto.gen/$(tr '[:upper:]' '[:lower:]' <<< "$path")"
)

func main() {
	for _, n := range []uint64{$list} {
		fmt.Println(m.Report(rt.NatOf(n)))
	}
}
EOF
pkg="$(tr '[:upper:]' '[:lower:]' <<< "${module%.*}")"
cat > "$h/Main.java" <<EOF
public class Main {
  public static void main(String[] args) {
    for (long n : new long[] {$list}) System.out.println($pkg.$last.report(java.math.BigInteger.valueOf(n)));
  }
}
EOF
crate="$(sed -n 's/^name = "\(.*\)"/\1/p' "$gen/${pre}rs/Cargo.toml" | head -1 | tr - _)"
# (it is lent the number, or given it)
lent=""; ! grep -rqs "pub fn report(n: &Nat" "$gen/${pre}rs/src/$(snake "$path").rs" || lent="&"
cat > "$h/host.rs" <<EOF
use $crate::rt::Nat;
use $crate::$(snake "$module" | sed 's/\./::/g')::report;

fn main() {
    for n in [${list}u64] {
        println!("{}", report(${lent}Nat::from(n)));
    }
}
EOF
bash "$(dirname "$0")/host-run.sh" "$name" "$answers" "$h" "$gen" "$pre"
