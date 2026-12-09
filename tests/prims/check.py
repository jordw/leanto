"""bin/test's check that every primitive the lowering can emit has a symbol in
every backend and runtime (lane build, after the Core IR is generated).

A primitive (`IR.Expr.prim op`) reaches a backend as a string. A backend prints
the ops it knows (a match arm, a table row, or a rewrite to another primitive)
and sends the rest to a runtime call whose name it derives from the op: Ruby,
Python and TypeScript call `rt.<op>`, Java `Rt.<lowerCamel op>`, Go
`<UpperCamel op>`; Rust has no fallback, so an op without an arm is a
`compile_error!`. A primitive without a symbol therefore fails only where a
program uses it: at host compile time in Go, Java and Rust, and when the line
runs in Ruby, Python and TypeScript. This check finds it statically.

The op set comes from the code, not from a list written here:
  - the tables in Leanto/ (`(``Name, "op")` rows; the Ordering tests, whose
    tags are constructors, are skipped), each `prim "op"`, and the two
    branches of `prim (if c then "a" else "b")`;
  - the fixed-width families, expanded from the `s!"uint{bits}_{p}"` templates
    of Lower/Prims.lean's uintPrims and sintPrims over the widths their loops
    list, and the `_boxed` variants of Lower/Expr.lean's boxedOp;
  - the Core IR of every fixture and example (tests/ir/Fixtures.json, written
    by bin/gen core), which must add no op the scan missed.
Which languages see an op follows the pass that produces it: the passes and
their language tests are read from Leanto/Cli.lean (ownership, in-place
updates, the erasure of boxed options). Ops that Lower produces unconditionally
reach every language; the `_boxed` names reach only the languages whose
options are nullable (Java, Go and Rust erase the marks).

A printer is read from its own source: an op is printed when its name is an
arm (`| "op"`, in an alternation, or a `("op", …)` table row), a family op
`uint<b>_<n>` is printed when its printer has an arm for `n` (or a
`startsWith` test on `n`), or the printer rewrites it (`| "op", … => .prim
"target"`) to a primitive that is printed. Every other op falls back to a
runtime call, which the runtime must define. Every runtime helper a printer
names (`rt "x"`, `rtCall "X"`, `useRt "X"`, …) must be defined too.

Exits 1 with one line per problem: `<language>: <op>: <reason>`, or
`<printer file>: <helper>: <reason>` for a helper a printer names.
"""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CLI = ROOT / "Leanto/Cli.lean"
FIXTURE_IR = ROOT / "tests/ir/Fixtures.json"
SNAKE = re.compile(r"^[a-z][a-z0-9_]*$")
ALL = frozenset({"ts", "rb", "py", "java", "go", "rs"})

# language -> the printer's backend file, its runtime, and its fallback call
LANGS = {
    "ts": {"backend": "TS", "fallback": "rt.{op}"},
    "rb": {"backend": "Ruby", "fallback": "Rt.{op}"},
    "py": {"backend": "Python", "fallback": "rt.{op}"},
    "java": {"backend": "Java", "fallback": "Rt.{lower_camel}"},
    "go": {"backend": "Go", "fallback": "{upper_camel}"},
    "rs": {"backend": "Rust", "fallback": None},
}
# the runtime of each language: the files whose declarations count
RUNTIME = {
    "ts": ["runtime/ts/runtime.ts"],
    "rb": ["runtime/rb/lib/leanto/runtime.rb"],
    "py": ["runtime/py/leanto_rt/__init__.py"],
    "java": sorted(str(p.relative_to(ROOT)) for p in (ROOT / "runtime/java/leanto/rt").glob("*.java")),
    "go": sorted(str(p.relative_to(ROOT)) for p in (ROOT / "runtime/go/rt").glob("*.go")),
    "rs": ["runtime/rs/rt.rs"],
}

# the functions of each printer that print primitives: arms, table rows,
# rewrites and the runtime calls they make. Not the type rules (TS `typeOf`,
# Rust `primTy`) nor naming helpers.
PRINTER_FUNCS = {
    "TS": ["prim", "primIndex", "uintPrim", "sintPrim", "binOps"],
    "Ruby": ["prim", "uintPrim", "sintPrim", "binOps"],
    "Python": ["prim", "uintPrim", "sintPrim", "binOps"],
    "Java": ["prim", "uintPrim", "sintPrim", "isBigCompare"],
    "Go": ["prim", "uintPrim", "sintPrim", "eqTy", "tmapPrim", "fallbackPrim"],
    "Rust": ["primP", "uintPrim", "sintPrim", "normE"],
}

# runtime helpers named as strings in a printer
HELPER = re.compile(r'\b(?:rt|rtConst|rtCall|useRt|rtE)\s+"([A-Za-z_][A-Za-z0-9_]*)"')
# a family loop's widths, (`UInt8, 8)
WIDTH = re.compile(r"\(`\w+,\s*(\d+)\)")
# ops produced only in Own.lean's `freeze` mode, which only Python runs
# (Cli.lean: `Leanto.IR.Own.run mods (freeze := true)` for py alone)
FREEZE_ONLY = {"freeze_fields"}


def lean(path: str) -> str:
    return (ROOT / path).read_text()


def def_text(text: str, name: str) -> str:
    """The text of the top-level definition `name`, from its line to the next
    column-0 declaration; empty when there is none."""
    m = re.search(rf"^(?:partial |private )?def {re.escape(name)}\b.*$", text, re.M)
    if not m:
        return ""
    end = re.search(r"^(?:partial |private )?(?:def |theorem |instance |abbrev |@\[|/--|--|mutual|end\b|namespace|section|structure|inductive)",
                    text[m.end():], re.M)
    return text[m.start(): m.end() + (end.start() if end else len(text) - m.end())]


def pass_gates() -> dict[str, frozenset[str]]:
    """The languages each pass runs in, read from Leanto/Cli.lean."""
    cli = CLI.read_text()

    def need(pattern: str, what: str) -> re.Match:
        m = re.search(pattern, cli)
        if not m:
            raise SystemExit(f"tests/prims/check.py: Leanto/Cli.lean: no {what} (the pattern changed?)")
        return m

    def langs(text: str) -> set[str]:
        return set(re.findall(r'"(\w+)"', text))

    own = langs(need(r'\[[^\]\n]*\]\.contains langCode then Leanto\.IR\.Own\.run', "ownership pass").group(0))
    freeze = {need(r'langCode == "(\w+)" then Leanto\.IR\.Own\.run mods \(freeze := true\)', "freeze pass").group(1)}
    inplace = ALL - {need(r'langCode == "(\w+)" then mods else Leanto\.IR\.InPlace\.inPlace', "in-place gate").group(1)}
    strings = ALL - {need(r'strings := langCode != "(\w+)"', "strings gate").group(1)}
    erased = langs(need(r'\[[^\]\n]*\]\.contains langCode then Leanto\.IR\.eraseOptionBoxes', "boxed-option erasure").group(0))
    return {"own": frozenset(own | freeze), "freeze": frozenset(freeze), "inplace": frozenset(inplace),
            "strings": frozenset(strings), "erased": frozenset(erased)}


def families() -> set[str]:
    """`uint<bits>_<p>`, `sint<bits>_<p>` and the conversions between widths,
    expanded from the templates of Lower/Prims.lean's uintPrims and sintPrims."""
    text = lean("Leanto/Lower/Prims.lean")
    out: set[str] = set()
    for fn in ("uintPrims", "sintPrims"):
        body = def_text(text, fn)
        widths = sorted({int(w) for w in WIDTH.findall(body)})
        pvals = sorted({p for _, p in re.findall(r'\("([A-Za-z_]+)", "([a-z_]+)"\)', body)})
        if not widths or not pvals:
            raise SystemExit(f"tests/prims/check.py: `{fn}` in Leanto/Lower/Prims.lean: no widths or names found")
        for t in set(re.findall(r's!"([a-z0-9_{}]+)"', body)):
            ops = [t.replace("{p}", p) for p in pvals] if "{p}" in t else [t]
            for var in ("{bits}", "{wf}", "{wt}"):
                ops = [o.replace(var, str(w)) for o in ops for w in widths]
            # the loop skips `src == dst`, so `sint<w>_to_sint<w>` is never produced
            out.update(o for o in ops if not re.fullmatch(r"sint(\d+)_to_sint\1", o))
    return out


def lowering_ops() -> dict[str, set[str]]:
    """The primitives the lowering can produce, with the files that produce them."""
    out: dict[str, set[str]] = {}

    def add(op: str, rel: str) -> None:
        if SNAKE.match(op):
            out.setdefault(op, set()).add(rel)

    table = re.compile(r"\(``?[\w.!?'₀]+(?:\s*\+\+[^,]*)?, (?:\[[^\]]*\], )?\"([a-z][a-z0-9_]*)\"")
    for f in sorted((ROOT / "Leanto").rglob("*.lean")):
        rel = f.relative_to(ROOT).as_posix()
        if rel.split("/")[1] in ("Backend", "Explore"):
            continue
        text = f.read_text()
        # not `orderingTests` (Lower/Inline.lean): its tags are Ordering's constructors
        skipped = def_text(text, "orderingTests")
        for m in table.finditer(text):
            if m.group(0) not in skipped:
                add(m.group(1), rel)
        for m in re.finditer(r'\bprim\s+"([a-z][a-z0-9_]*)"', text):
            add(m.group(1), rel)
        for m in re.finditer(r"\bprim\s*\(if\b[^\n]*", text):
            for lit in re.findall(r'(?:then|else)\s+"([a-z][a-z0-9_]*)"', m.group(0)):
                add(lit, rel)
    for op in re.findall(r'"([a-z_]+)"', def_text(lean("Leanto/Lower/Prims.lean"), "boxedPrims")):
        add(op + "_boxed", "Leanto/Lower/Expr.lean")
    for side in re.findall(r'=> "(\w+)"', def_text(lean("Leanto/Lower/Expr.lean"), "boxedOp")):
        if side in ("in", "out", "both"):
            add(f"option_map_boxed_{side}", "Leanto/Lower/Expr.lean")
    for op in families():
        add(op, "Leanto/Lower/Prims.lean")
    return out


def fixture_ops() -> set[str]:
    """The ops in the Core IR of every fixture and example (bin/gen core)."""
    if not FIXTURE_IR.exists():
        raise SystemExit(f"tests/prims/check.py: {FIXTURE_IR.relative_to(ROOT)} is missing (bin/gen core writes it)")
    out: set[str] = set()

    def walk(x) -> None:
        if isinstance(x, dict):
            if x.get("k") == "prim" and isinstance(x.get("op"), str):
                out.add(x["op"])
            for v in x.values():
                walk(v)
        elif isinstance(x, list):
            for v in x:
                walk(v)

    walk(json.loads(FIXTURE_IR.read_text()))
    return out


def languages_of(op: str, files: set[str], gates: dict[str, frozenset[str]]) -> frozenset[str]:
    """The languages that can see `op`: the union over the passes producing it."""
    if op in FREEZE_ONLY:
        return gates["freeze"]
    out: set[str] = set()
    for f in files:
        if f == "Leanto/Own.lean":
            out |= gates["own"]
        elif f == "Leanto/InPlace.lean":
            out |= gates["inplace"]
        else:
            out |= ALL
    if op.startswith("strbuf_"):
        out &= gates["strings"]
    return frozenset(out)


def unboxed(op: str) -> str:
    """Lean's `IR.unboxedOp`: the op without its `_boxed` mark."""
    parts = op.split("_boxed")
    return parts[0] if len(parts) == 2 else op


def printer(backend: str) -> tuple[str, str]:
    """The printing functions of a backend's source, and its file."""
    path = f"Leanto/Backend/{backend}.lean"
    text = lean(path)
    parts = [def_text(text, fn) for fn in PRINTER_FUNCS[backend]]
    return "\n".join(p for p in parts if p), path


def printed_by_arm(region: str, op: str) -> bool:
    q = re.escape(op)
    return bool(re.search(rf'\|\s*"{q}"\s*(?:[,=|]|=>)', region) or re.search(rf'\(\s*"{q}"\s*,', region))


def printed_by_family_arm(region: str, op: str) -> bool:
    """`uint<b>_<n>` / `sint<b>_<n>` printed by its name `n`: an arm for `n`, or a
    prefix test on it (`n.startsWith "to_sint"`)."""
    m = re.match(r"^[us]int\d+_(.+)$", op)
    if not m:
        return False
    name = m.group(1)
    if re.search(rf'\|\s*"{re.escape(name)}"\s*[,=]', region):
        return True
    return any(name.startswith(p) for p in re.findall(r'startsWith\s+"([a-z_]+)"', region))


def rewrites(region: str) -> dict[str, str]:
    """`| "op", … => .prim "target"`: an op the printer turns into another primitive."""
    out: dict[str, str] = {}
    for m in re.finditer(r'\|\s*"([a-z][a-z0-9_]*)"[^=\n]*=>\s*\.prim\s+"([a-z][a-z0-9_]*)"', region):
        out.setdefault(m.group(1), m.group(2))
    return out


def printed(region: str, rw: dict[str, str], op: str, depth: int = 0) -> bool:
    if printed_by_arm(region, op) or printed_by_family_arm(region, op):
        return True
    return op in rw and depth < 4 and printed(region, rw, rw[op], depth + 1)


def fallback(lang: str, op: str) -> str | None:
    spec = LANGS[lang]["fallback"]
    if spec is None:
        return None
    parts = op.split("_")
    upper = "".join(p[:1].upper() + p[1:] for p in parts)
    lower = parts[0] + "".join(p[:1].upper() + p[1:] for p in parts[1:])
    return spec.format(op=op, upper_camel=upper, lower_camel=lower)


def defined(lang: str, name: str, text: str) -> bool:
    """Does the runtime of `lang` declare `name`?"""
    q = re.escape(name)
    if lang == "ts":
        pat = rf"^export\s+(?:async\s+)?(?:function|const|let|class|type|interface|var)\s+{q}\b"
    elif lang == "py":
        pat = rf"^(?:def|class)\s+{q}\b|^{q}\s*[:=]"
    elif lang == "rb":
        pat = rf"\bdef\s+(?:self\.)?{q}\b|^\s*{q}\s*="
    elif lang == "go":
        pat = rf"^func\s+(?:\([^)]*\)\s*)?{q}[(\[]|^(?:type|var|const)\s+{q}\b|^\s+{q}\s*="
    elif lang == "java":
        # a method or type declared at the start of a line (a call such as
        # `return f(x)` is not a declaration)
        pat = (rf"\b(?:class|interface|record|enum)\s+{q}\b"
               rf"|^\s*(?:(?:public|private|protected|static|final|abstract|synchronized)\s+)*"
               rf"(?!(?:return|throw|new|else)\b)[A-Za-z_][\w<>\[\],.? ]*\s+{q}\s*\(")
    else:
        pat = rf"\b(?:fn|struct|enum|type|const|static|mod|trait)\s+{q}\b"
    return re.search(pat, text, re.M) is not None


def main() -> int:
    problems: list[str] = []
    gates = pass_gates()
    static = lowering_ops()
    fx = fixture_ops()
    for op in sorted(fx - set(static)):
        problems.append(f"tests/ir/Fixtures.json: `{op}` is in the Core IR, but the scan of Leanto/ did not find it "
                        "(extend tests/prims/check.py's scan)")
    ops = {op: languages_of(op, files, gates) for op, files in static.items()}
    for op in fx - set(ops):
        ops[op] = ALL

    for lang, spec in LANGS.items():
        region, src = printer(spec["backend"])
        text = "\n".join((ROOT / p).read_text() for p in RUNTIME[lang])
        for n in sorted(set(HELPER.findall(region)) - {"self"}):
            if not defined(lang, n, text):
                problems.append(f"{src}: runtime helper `{n}` is not defined in {', '.join(RUNTIME[lang])}")
        rw = rewrites(region)
        derived: dict[str, str] = {}
        for op, langs in sorted(ops.items()):
            if lang not in langs:
                continue
            # a boxed op is erased in the languages whose options nest (Cli.lean)
            op = unboxed(op) if lang in gates["erased"] else op
            if printed(region, rw, op):
                continue
            fb = fallback(lang, op)
            if fb is None:
                problems.append(f"{lang}: {op}: no {spec['backend']} arm (Rust has no fallback: the printer's "
                                "`compile_error!` at host compile time)")
            else:
                derived[op] = fb
        for op, fb in sorted(derived.items()):
            name = fb.split(".")[-1]
            if not defined(lang, name, text):
                problems.append(f"{lang}: {op}: no {spec['backend']} arm, and the runtime does not define `{name}` "
                                f"(the fallback call `{fb}`)")
    for p in problems:
        print(p, file=sys.stderr)
    if not problems:
        print(f"prims: {len(ops)} primitives, each printed or with a runtime symbol, in six languages")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
