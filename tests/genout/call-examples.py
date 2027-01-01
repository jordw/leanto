"""See call-examples.sh. Usage: call-examples.py <the folder with the generated code>"""
import pathlib, re, subprocess, sys

D = pathlib.Path(sys.argv[1])
section = lambda file: re.search(r"\n#+ Call the generated code\n(.*?)\n#+ [A-Z]", re.sub(r"(?ms)^```.*?^```$", lambda m: m[0].replace("\n#", "\n\0#"), pathlib.Path(file).read_text()), re.S)[1].replace("\0", "")
guide, readme = section("docs/guide.md"), section("README.md")
TAG = {"ts": "ts", "py": "python", "rb": "ruby", "go": "go", "java": "java", "rs": "rust"}

def run(cmd, cwd, ok=True):
    r = subprocess.run(cmd, cwd=cwd, shell=True, capture_output=True, text=True)
    assert not ok or r.returncode == 0, f"{cmd} in {cwd}:\n{r.stdout}{r.stderr}"
    return r.stdout.strip() if ok else r.stdout + r.stderr

def program(lang, dir, text, crate):
    """Runs a program that is beside `logic/`, set up as the guide says."""
    main = {"ts": "main.ts", "py": "main.py", "rb": "main.rb", "go": "main.go", "java": "Main.java", "rs": "src/main.rs"}[lang]
    (dir / main).parent.mkdir(exist_ok=True)
    (dir / main).write_text(text)
    if lang == "ts": (dir / "package.json").write_text('{"type":"module"}')
    if lang == "go" and not (dir / "go.mod").exists():
        run("go mod init app && go mod edit -require=leanto.gen@v0.0.0 -replace=leanto.gen=./logic", dir)
    if lang == "rs":
        (dir / "Cargo.toml").write_text(f'[package]\nname = "app"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\n{crate} = {{ path = "logic" }}\n[workspace]\n')
    return run({"ts": "node main.ts", "py": "python main.py", "rb": "ruby main.rb", "go": "go run .", "rs": "cargo run -q --color never",
                "java": "mkdir -p out && javac -d out Main.java $(find logic -name '*.java') && java -cp out Main"}[lang], dir)

def lean(imports, lines):
    f = D / "Expected.lean"
    f.write_text("".join(f"import {i}\n" for i in imports) + "\n".join(lines) + "\n")
    return run(f"lake env lean {f}", "dev").splitlines()

# the programs
expected = re.findall(r"\d+", lean(["Examples.SplitBill"], ["#eval IO.println (Examples.SplitBill.split 10000 3)"])[0])
for lang, tag in TAG.items():
    text = re.search(rf"```{tag}\n(.*?)```", guide, re.S)[1]
    got = program(lang, D / "Examples.SplitBill" / lang, text, "split_bill")
    assert re.findall(r"\d+", got) == expected, f"the guide's {tag} program prints {got}; Lean gives {expected}"
    shown = re.search(rf"```{tag}\n(.*?)```", readme, re.S)[1]
    for l in shown.strip().splitlines():
        for part in re.findall(r'"[^"]+"', l) if l.startswith("import (") else [l.strip().rstrip(";")]:
            assert part in text, f"README.md's {tag} example has {part!r}, which the guide's program doesn't"

# the table: | Lean | a value in each of three languages |, twice
rows = {}
for table in re.findall(r"(?m)(?:^\|.*\n)+", guide + "\n"):
    head, _, *body = [[c.strip() for c in l.strip("|").split(" | ")] for l in table.strip().splitlines()]
    if head[0].strip("| ") != "Lean": continue
    names = {"TypeScript": "ts", "Python": "py", "Ruby": "rb", "Go": "go", "Java": "java", "Rust": "rs"}
    for cells in body:
        for h, c in zip(head[1:], cells[1:]):
            rows.setdefault(re.search(r"`(.*?)`", cells[0])[1], {})[names[h.strip("| ")]] = re.search(r"`(.*?)`", c)[1]
OF = {"(3 : Nat)": "nat", "(-3 : Int)": "int", "true": "bool", '"tea"': "string", "[1, 2]": "list", "(none : Option Nat)": "option",
      "some 3": "option", '(3, "tea")': "pair", 'Line.mk "tea" 3': "line", "Pay.cash": "pay", 'Pay.card "1234"': "pay", "Size.small": "size", "(.ok 3 : Except String Nat)": "outcome"}
assert set(rows) == set(OF) and all(len(r) == 6 for r in rows.values()), f"the guide's table has {rows}"
expected = lean(["tests.fixtures.machine.Shop"], ["open Shop"] + [f"#eval IO.println (Shop.{OF[v]} ({v}))" for v in rows])

def host(lang, dir):
    """Prints a line for each value of the table: what the function of its type says."""
    vals = [(OF[v], r[lang]) for v, r in rows.items()]
    file = lambda pat: next(p for p in (dir / "logic").rglob(pat) if "sig" not in p.parts)
    each = lambda form: "\n".join(form(f, x) for f, x in vals)
    if lang == "ts":
        return 'import * as shop from "./logic/tests/fixtures/machine/Shop.ts";\n' + each(lambda f, x: f"console.log(shop.{f}({x}));")
    if lang == "py":
        src = file("shop.py").read_text()
        fn = lambda f: f if f"def {f}(" in src else f + "_"
        return "from logic.tests.fixtures.machine import shop\nfrom logic.tests.fixtures.machine.shop import Line, PayCash, PayCard\nfrom logic.leanto.result import ExceptOk\n" + each(lambda f, x: f"print(shop.{fn(f)}({x}))")
    if lang == "rb":
        return 'require_relative "logic/tests/fixtures/machine/shop"\nShop = Tests::Fixtures::Machine::Shop\n' + each(lambda f, x: f"puts Shop.{f}({x})")
    if lang == "go":
        src = file("shop.go").read_text()
        fn = lambda f: next(n for n in (f.title() + "2", f.title()) if f"func {n}(" in src)
        return 'package main\nimport ("fmt"; "leanto.gen/leanto/result"; "leanto.gen/rt"; "leanto.gen/tests/fixtures/machine/shop")\nfunc main() {\nn := rt.NatOf(3)\n' + each(lambda f, x: f"fmt.Println(shop.{fn(f)}({x}))") + "\n}\n"
    if lang == "java":
        src = file("Shop.java").read_text()
        fn = lambda f: f if f" {f}(" in src else f + "_"
        return "import java.math.BigInteger;\nimport java.util.List;\nimport leanto.Result;\nimport leanto.Rt;\nimport tests.fixtures.machine.Shop;\nclass Main { public static void main(String[] a) {\n" + each(lambda f, x: f"System.out.println(Shop.{fn(f)}({x}));") + "\n} }\n"
    src = file("shop.rs").read_text()
    borrows = lambda f: "&" if re.search(rf"pub fn {f}\(x: &", src) else ""
    return "use shop::{leanto::result::Except, rt::{Int, Nat}, tests::fixtures::machine::shop::{self as s, Line, Pay, Size}};\nfn main() {\n" + each(lambda f, x: f'println!("{{}}", s::{f}({borrows(f)}{x}));') + "\n}\n"

for lang in TAG:
    dir = D / "tests.fixtures.machine.Shop" / lang
    got = program(lang, dir, host(lang, dir), "shop").splitlines()
    assert got == expected, f"the guide's {lang} values give {got}; Lean gives {expected}"

# the table of conversions: | To do | Go | Java | Rust |, each of which gives the number that Lean has
N, I = "300", "-7"
WANT = {"read a `Nat`": f"({N} : Nat)", "read an `Int`": f"({I} : Int)", "`n` as 64 bits": f"({N} : Nat).toUInt64", "`i` as 64 bits": f"({I} : Int).toInt64",
        "`n` as text": f"toString ({N} : Nat)", "`n + m`": f"({N} : Nat) + 45"}
table = next(t for t in re.findall(r"(?m)(?:^\|.*\n)+", guide) if t.startswith("| To do |"))
cells = [[c.strip() for c in l.strip().strip("|").split(" | ")] for l in table.strip().splitlines()[2:]]
assert [c[0] for c in cells] == list(WANT), f"the guide's table of conversions has {cells}"
expected = lean([], [f"#eval IO.println ({e})" for e in WANT.values()])
code = {l: [c[k].strip("`") for c in cells] for k, l in enumerate(["go", "java", "rs"], 1)}
PROGRAMS = {
    "go": lambda es: 'package main\nimport ("fmt"; "strconv"; "leanto.gen/rt")\nfunc main() {\n' + f"n, m, i := rt.NatOf({N}), rt.NatOf(45), rt.IntOf({I})\n" + "\n".join(f"fmt.Println({e})" for e in es) + "\n}\n",
    "java": lambda es: "import java.math.BigInteger;\nclass Main { public static void main(String[] a) {\n" + f"var n = BigInteger.valueOf({N}); var m = BigInteger.valueOf(45); var i = BigInteger.valueOf({I});\n" + "\n".join(f"System.out.println({e});" for e in es) + "\n} }\n",
    "rs": lambda es: "use split_bill::rt::{Int, Nat};\nfn main() {\n" + f"let (n, m, i) = (Nat::from({N}), Nat::from(45), Int::from({I}));\n" + "\n".join(f'println!("{{}}", {e}{".unwrap()" if "parse" in e or "_u64" in e or "_i64" in e else ""});' for e in es) + "\n}\n"}
for lang, es in code.items():
    # (Go prints whether it fits, or the error, after the number)
    got = [l.split()[0] for l in program(lang, D / "Examples.SplitBill" / lang, PROGRAMS[lang](es), "split_bill").splitlines()]
    assert got == expected, f"the guide's {lang} conversions give {got}; Lean gives {expected}"

# what a wrong argument does, as the guide says it
BAD = {"ts": ('import { split } from "./logic/Examples/SplitBill.ts";\nsplit(-1n, 3n);', "TypeError"),
       "py": ("from logic.examples.split_bill import split\nsplit(-1, 3)", "ValueError"),
       "rb": ('require_relative "logic/examples/split_bill"\nExamples::SplitBill.split(-1, 3)', "ArgumentError"),
       "java": ("import java.math.BigInteger;\nclass Main { public static void main(String[] a) { examples.SplitBill.split(BigInteger.valueOf(-1), BigInteger.TWO); } }", "IllegalArgumentException")}
for lang, (text, error) in BAD.items():
    try: program(lang, D / "Examples.SplitBill" / lang, text, "")
    except AssertionError as e: assert error in str(e) and "expected" in str(e), e
    else: raise AssertionError(f"{lang} took -1")
    assert f"`{error}`" in guide, f"the guide doesn't say {error}"
print(f"{len(TAG)} programs and {6 * len(rows)} values are taken as the guide says")
