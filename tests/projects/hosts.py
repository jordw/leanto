"""Writes the host that calls `report` of each model that was generated: hosts.py <language> <directory of its files> <model>...
Prints the models whose files are there. run.sh runs it, and compares what it says with what Lean says (`hosts.py lean`, to stdout)."""
import os, re, sys

NS = list(range(8))


def snake(s): return re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", s).lower()


def main():
    lang, out, models = sys.argv[1], sys.argv[2], sys.argv[3:]
    if lang == "lean":
        print("\n".join(f"import {m}.Api" for m in models))
        print("def main : IO Unit := do")
        for m in models: print(f"  for n in {NS} do IO.println s!\"{m} {{n}} {{{m}.report n}}\"")
        return
    file = {
        "ts": lambda m: f"{m}/Api.ts", "py": lambda m: f"{snake(m)}/api.py", "rb": lambda m: f"{snake(m)}/api.rb",
        "go": lambda m: f"{m.lower()}/api/api.go", "java": lambda m: f"{m.lower()}/Api.java", "rs": lambda m: f"src/{snake(m)}/api.rs"}[lang]
    models = [m for m in models if os.path.exists(f"{out}/{file(m)}")]
    ns, lines = ", ".join(map(str, NS)), []

    def write(name, *parts):
        os.makedirs(os.path.dirname(f"{out}/{name}") or ".", exist_ok=True)
        open(f"{out}/{name}", "w").write("\n".join(sum(parts, [])) + "\n")

    if lang == "ts":
        write("host.ts", [f'import * as {m} from "./{m}/Api.ts";' for m in models],
            [f"for (const n of [{ns}]) console.log(`{m} ${{n}} ${{{m}.report(BigInt(n))}}`);" for m in models])
    elif lang == "py":
        write("host.py", [f"from .{snake(m)} import api as {snake(m)}" for m in models],
            [f'for n in [{ns}]:\n    print(f"{m} {{n}} {{{snake(m)}.report(n)}}")' for m in models])
    elif lang == "rb":
        write("host.rb", [f'require_relative "{snake(m)}/api"' for m in models],
            [f'[{ns}].each {{ |n| puts "{m} #{{n}} #{{{m}::Api.report(n)}}" }}' for m in models])
    elif lang == "go":
        write("host/main.go", ["package main", "", "import (", '\t"fmt"', '\t"leanto.gen/rt"'], [f'\t{m.lower()} "leanto.gen/{m.lower()}/api"' for m in models],
            [")", "", "func main() {"], [f'\tfor _, n := range []uint64{{{ns}}} {{\n\t\tfmt.Println("{m}", n, {m.lower()}.Report(rt.NatOf(n)))\n\t}}' for m in models], ["}"])
    elif lang == "java":
        write("Host.java", ["public class Host {", "  public static void main(String[] args) {"],
            [f'    for (long n : new long[] {{{ns}}}) System.out.println("{m} " + n + " " + {m.lower()}.Api.report(java.math.BigInteger.valueOf(n)));' for m in models],
            ["  }", "}"])
    else:
        crate = re.search(r'^name = "(.*)"', open(f"{out}/Cargo.toml").read(), re.M).group(1).replace("-", "_")
        def lent(m): return "&" if re.search(r"pub fn report\(\w+: &Nat", open(f"{out}/{file(m)}").read()) else ""
        write("examples/host.rs", ["fn main() {"],
            [f'    for n in [{ns}u64] {{\n        println!("{m} {{n}} {{}}", {crate}::{snake(m)}::api::report({lent(m)}{crate}::rt::Nat::from(n)));\n    }}' for m in models], ["}"])
    print(" ".join(models))


main()
