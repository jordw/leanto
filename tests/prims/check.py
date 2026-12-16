"""bin/test's check that every primitive the lowering can emit has a symbol in
every backend and runtime (lane build, after the Core IR is generated).

A primitive (`IR.Expr.prim op`) is a `Prim` (Leanto/IR/Prim.lean): a constructor
(`.nat_add`, `Prim.float .add`, `Prim.tmap .get`), or a fixed-width family member
`Prim.uint bits op` / `Prim.sint bits op`, whose operation is a string. A backend
prints the ops it knows (a match arm, a table row, or a rewrite to another
primitive) and sends the rest to a runtime call whose name it derives from the
op's name (`Prim.name`): Ruby, Python and TypeScript call `rt.<op>`, Java
`Rt.<lowerCamel op>`, Go `<UpperCamel op>`; Rust has no fallback, so an op without
an arm is a `compile_error!`. A primitive without a symbol therefore fails only
where a program uses it: at host compile time in Go, Java and Rust, and when the
line runs in Ruby, Python and TypeScript. This check finds it statically.

The op set comes from the code, not from a list written here:
  - the constructors of `Prim`, `FloatPrim` and `TmapPrim` (Leanto/IR/Prim.lean,
    read by tests/prims/primnames.py) that Lean code outside the backends spells
    (`.nat_add`, `Prim.float .add`: the lowering's tables, the passes, the
    fixtures' builders). A constructor only a backend spells is not produced;
  - the `_boxed` variants of Lower/Prims.lean's boxedPrims, which Lower/Expr.lean's
    boxedOp derives by `op.name ++ "_boxed"`;
  - the fixed-width families, expanded from the `Prim.uint bits op` /
    `Prim.sint bits op` calls of Lower/Prims.lean's uintPrims and sintPrims over
    the widths their loops list;
  - the Core IR of every fixture and example (tests/ir/Fixtures.json, written
    by bin/gen core), which must add no op the scan missed.
Which languages see an op follows the pass that produces it: the passes and
their language tests are read from Leanto/Cli.lean (ownership, in-place
updates, the erasure of boxed options). Ops that Lower produces unconditionally
reach every language; the `_boxed` names reach only the languages whose
options are nullable (Java, Go and Rust erase the marks).

A printer is read from its own source: an op is printed when its constructor is
a general arm (`| .op`, in an alternation, or a `(.op, …)` table row, with an
argument pattern accepting general arguments: an arm matching only `.lit …`
arguments prints nothing for a general call, except the ops the IR emits only
with a literal argument, `LITERAL_ONLY_OK`), a family op
`uint<b>_<n>` is printed when its printer has an arm for `n` (or a
`startsWith` test on `n`), or the printer rewrites it (`| .op, … => .prim .target`)
to a primitive that is printed. Every other op falls back to a runtime call,
which the runtime must define. Every runtime helper a printer names (`rt "x"`,
`rtCall "X"`, `useRt "X"`, …) must be defined too.

Exits 1 with one line per problem: `<language>: <op>: <reason>`, or
`<printer file>: <helper>: <reason>` for a helper a printer names.
"""

import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import primnames  # noqa: E402

ROOT = primnames.ROOT
CLI = ROOT / "Leanto/Cli.lean"
FIXTURE_IR = ROOT / "tests/ir/Fixtures.json"
SNAKE = re.compile(r"^[a-z][a-z0-9_]*$")
ALL = frozenset({"ts", "rb", "py", "java", "go", "rs"})
FAMILY = re.compile(r"^(uint|sint)\d+_(.+)$")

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
    "Ruby": ["bPrim", "bUint", "bSint", "binOps"],
    "Python": ["prim", "primSp", "seqSp", "uintSp", "sintSp", "binOps"],
    "Java": ["bPrim", "uintPrim", "sintPrim", "isBigCompare"],
    "Go": ["prim", "uintPrim", "sintPrim", "eqTy", "tmapPrim", "fallbackPrim"],
    "Rust": ["primP", "uintPrim", "sintPrim", "normE"],
}

# runtime helpers named as strings in a printer
HELPER = re.compile(r'\b(?:rt|rtConst|rtCall|useRt|rtE)\s+"([A-Za-z_][A-Za-z0-9_]*)"')
# a family loop's widths, (`UInt8, 8)
WIDTH = re.compile(r"\(`\w+,\s*(\d+)\)")
# `IR.Prim.uint 8 "eq"` / `.sint bits "of_bool"`-style calls with a literal operation
FAMILY_LIT = re.compile(r'(?:\bIR\.Prim\.|\.)(uint|sint)\s+(\d+)\s+"([a-z][a-z0-9_]*)"')
# `IR.Prim.<fam> <bits> <op>` in Lower/Prims.lean's loops: bits a literal or a
# loop variable, op a literal, a `s!"to_sint{wt}"` template, or the loop's `p`
FAMILY_CALL = re.compile(
    r'\bIR\.Prim\.(uint|sint)\s+(\w+)\s+(?:(s!)?"([^"]*)"|(p)\b)')
# ops produced only in Own.lean's `freeze` mode, which only Python runs
# (Cli.lean: `Leanto.IR.Own.run mods (freeze := true)` for py alone)
FREEZE_ONLY = {"freeze_fields"}
# ops the lowering produces only where lists are chains of cells (`seqKinds`,
# Cli.lean's `let seqKinds := [...].contains langCode`): Lower/Expr.lean lowers
# `List.get?Internal` to `list_get_opt` there, and to `Leanto.Impl.listGet?`, an
# array index, elsewhere
SEQ_KINDS_ONLY = {"list_get_opt"}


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
    inplace = ALL - langs(need(r'let mods := if [^\n]* then mods else Leanto\.IR\.InPlace\.inPlace', "in-place gate").group(0))
    # where it runs, the in-place pass makes builders of strings too (`strings := true`)
    need(r'strings := true[^}\n]*\} mods', "strings gate")
    strings = inplace
    erased = langs(need(r'\[[^\]\n]*\]\.contains langCode then Leanto\.IR\.eraseOptionBoxes', "boxed-option erasure").group(0))
    seq_kinds = langs(need(r'let seqKinds := \[[^\]\n]*\]\.contains langCode', "seqKinds languages").group(0))
    return {"own": frozenset(own | freeze), "freeze": frozenset(freeze), "inplace": frozenset(inplace),
            "strings": frozenset(strings), "erased": frozenset(erased), "seq_kinds": frozenset(seq_kinds)}


def families() -> set[str]:
    """`uint<bits>_<op>` and `sint<bits>_<op>`, from the `Prim.uint` / `Prim.sint`
    calls of Lower/Prims.lean's uintPrims and sintPrims.

    A call's bits are a literal or the loop's width variable (over the widths
    the loop lists); its op is a literal, a `s!"to_sint{…}"` template (over the
    sint widths, the only templates there are), or the loop's `p` (the second
    element of the loop's `("Name", "op")` rows). `sint<w>_to_sint<w>` is never
    produced (the loop skips `src == dst`)."""
    prims = lean("Leanto/Lower/Prims.lean")
    tables: dict[str, tuple[str, list[int], set[str]]] = {}
    for fn in ("uintPrims", "sintPrims"):
        body = def_text(prims, fn)
        widths = sorted({int(w) for w in WIDTH.findall(body)})
        pvals = {p for _, p in re.findall(r'\("([A-Za-z_]+)", "([a-z_]+)"\)', body)}
        if not widths or not pvals:
            raise SystemExit(f"tests/prims/check.py: `{fn}` in Leanto/Lower/Prims.lean: no widths or names found")
        tables[fn] = (body, widths, pvals)
    sint_widths = tables["sintPrims"][1]
    out: set[str] = set()
    for body, widths, pvals in tables.values():
        for m in FAMILY_CALL.finditer(body):
            fam, bits_tok, template, op_lit, p_var = m.group(1), m.group(2), m.group(3), m.group(4), m.group(5)
            bits = [int(bits_tok)] if bits_tok.isdigit() else widths
            if p_var:
                ops = sorted(pvals)
            elif template:
                if not op_lit.startswith("to_sint{"):
                    raise SystemExit(f"tests/prims/check.py: Lower/Prims.lean: template `{op_lit}` is not "
                                     "one this check expands (teach it the new shape)")
                ops = [re.sub(r"\{\w+\}", str(w), op_lit) for w in sint_widths]
            else:
                ops = [op_lit]
            for b in bits:
                for op in ops:
                    # `sint<w>_to_sint<w>` (a same-width conversion) is never produced
                    if fam == "sint" and op == f"to_sint{b}":
                        continue
                    out.add(f"{fam}{b}_{op}")
    if not any(o.startswith("uint") for o in out) or not any(o.startswith("sint") for o in out):
        raise SystemExit("tests/prims/check.py: no uint/sint family found in Leanto/Lower/Prims.lean")
    return out


def lowering_ops() -> dict[str, set[str]]:
    """The primitives the lowering can produce, with the files that produce them."""
    names = primnames.prim_names()
    out: dict[str, set[str]] = {}

    def add(op: str, rel: str) -> None:
        if SNAKE.match(op):
            out.setdefault(op, set()).add(rel)

    for f in sorted((ROOT / "Leanto").rglob("*.lean")):
        rel = f.relative_to(ROOT).as_posix()
        # the backends print ops, they do not produce them; Prim.lean names all of them
        if rel.split("/")[1] in ("Backend", "Explore") or f.name == "Prim.lean":
            continue
        text = f.read_text()
        for op in primnames.ctor_uses(text, names):
            add(op, rel)
        for m in FAMILY_LIT.finditer(text):
            add(f"{m.group(1)}{m.group(2)}_{m.group(3)}", rel)
    # `op.name ++ "_boxed"` in Lower/Expr.lean's boxedOp: the boxed variant of each
    # op in Lower/Prims.lean's boxedPrims, which must be a Prim name
    for op in re.findall(r"\.([a-z_][a-z0-9_]*)", def_text(lean("Leanto/Lower/Prims.lean"), "boxedPrims")):
        if op + "_boxed" not in names:
            raise SystemExit(f"tests/prims/check.py: boxedPrims lists `{op}`, which has no `{op}_boxed` Prim")
        add(op + "_boxed", "Leanto/Lower/Expr.lean")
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
    if op in SEQ_KINDS_ONLY:
        return gates["seq_kinds"]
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


# the templates a backend's printer calls in another file: TypeScript writes the
# primitives the checker reads by TSLower.lean's `primTpl` (Leanto/Backend/TS.lean, `prim`)
PRINTER_EXTRA = {
    "TS": ("Leanto/Backend/TSLower.lean", ["primTpl", "opqTpl", "uintTpl", "sintTpl", "binOps", "rtPrims"]),
}


def printer(backend: str) -> tuple[str, str]:
    """The printing functions of a backend's source, and its file."""
    path = f"Leanto/Backend/{backend}.lean"
    text = lean(path)
    parts = [def_text(text, fn) for fn in PRINTER_FUNCS[backend]]
    if backend in PRINTER_EXTRA:
        extra, fns = PRINTER_EXTRA[backend]
        etext = lean(extra)
        parts += [def_text(etext, fn) for fn in fns]
    return "\n".join(p for p in parts if p), path


# Ops a printer arm matches only on a literal argument, but which the IR
# only ever emits with a literal argument, so no general call exists to fall
# back: `n53_lit`/`i53_lit` are written only by the simplify rewrite of a
# literal `n53_of_nat`/`i53_of_nat` (Leanto/IR.lean) and by `Machine.lit`,
# always as `.prim .n53_lit [.lit (.nat _)]`. `consume_arg` is likewise
# emitted only by Own.lean's consumeWrapper, always with a string-literal
# label second. Every other op needs a general arm or a runtime symbol
# (see printed_by_ctor).
LITERAL_ONLY_OK = {"n53_lit", "i53_lit", "consume_arg"}


def _general_elem(e: str) -> bool:
    """A pattern element accepting any value: a plain variable (or `_`, or
    `x@y` of plain variables). `.lit …`, `.prim …`, a literal, a nested
    constructor pattern: each accepts only some values."""
    e = e.strip()
    if not e:
        return True
    if re.fullmatch(r"[A-Za-z_][\w?'·]*", e):
        return True
    if "@" in e:
        return all(_general_elem(p) for p in e.split("@"))
    if e.startswith("(") and e.endswith(")"):
        return all(_general_elem(p) for p in _split_top(e[1:-1]))
    return False


def _split_top(s: str) -> list[str]:
    """Split `s` on top-level commas (bracket depth 0)."""
    out, cur, depth = [], "", 0
    for ch in s:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        if ch == "," and depth == 0:
            out.append(cur)
            cur = ""
        else:
            cur += ch
    out.append(cur)
    return out


def _pattern_general(rest: str, table_row: bool) -> bool:
    """Does the pattern after a printer arm's constructor (`rest` is the text
    following the constructor) accept general arguments? `, [a, b] =>`,
    `, args =>` and an op-only arm do; `, [.lit (.nat k)] =>` does not: it
    fires only for a literal argument, so a general call of the op still
    falls back to a runtime call the runtime may not define. A table row
    `(.op, …)` takes whatever arguments there are."""
    if table_row:
        return True
    s = rest.lstrip()
    if s.startswith(("=>", "|", "=", ")")):
        return True
    if not s.startswith(","):
        return True
    after = s[1:].lstrip()
    if after.startswith("["):
        depth = 0
        for i, ch in enumerate(after):
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth -= 1
                if depth == 0:
                    return all(_general_elem(e) for e in _split_top(after[1:i]))
        return False
    head = after.split("=>", 1)[0]
    return ".lit" not in head and ".prim" not in head


def printed_by_ctor(region: str, op: str) -> bool:
    """`op` has a general arm of the printer: its constructor starts an
    alternative (`| .op`, `| .a | .op`, `| (Prim.float .op)`), or a table
    row (`(.op, …)`), and the arm's argument pattern accepts general
    arguments (see _pattern_general). An arm matching only literal
    arguments does not count: the op would still fall back at runtime."""
    arm = re.compile(rf"(?P<anchor>\|\s*|\(\s*){primnames.ctor_pattern(op)}\s*\)?")
    return any(_pattern_general(region[m.end():], m.group("anchor").startswith("("))
               for m in arm.finditer(region))


def printed_by_ctor_any(region: str, op: str) -> bool:
    """`op`'s constructor starts any arm or table row, literal-only or not
    (the pre-generality reading; used only for LITERAL_ONLY_OK)."""
    arm = re.compile(rf"(?:\|\s*|\(\s*){primnames.ctor_pattern(op)}\s*\)?\s*(?:[,=|)\]]|=>)")
    return arm.search(region) is not None


def printed_by_family_arm(region: str, op: str) -> bool:
    """`uint<b>_<n>` / `sint<b>_<n>` printed by its name `n`: an arm for `n` (a
    string, the family's operation), or a prefix test on it (`n.startsWith "to_sint"`)."""
    m = FAMILY.match(op)
    if not m:
        return False
    name = m.group(2)
    if re.search(rf'\|\s*"{re.escape(name)}"\s*[,=]', region):
        return True
    return any(name.startswith(p) for p in re.findall(r'startsWith\s+"([a-z_]+)"', region))


def rewrites(region: str) -> dict[str, str]:
    """`| .op, … => .prim .target`: an op the printer turns into another primitive."""
    tok = primnames.CTOR_TOKEN
    out: dict[str, str] = {}
    pat = (r"(?:\|\s*|\(\s*)" + tok + r"[^=\n]*=>\s*\(?\s*\.prim\s+\(?\s*" + tok)
    for m in re.finditer(pat, region):
        src = primnames.ctor_token(m.group(1), m.group(2))
        dst = primnames.ctor_token(m.group(3), m.group(4))
        # a rewrite that fires only on literal arguments rewrites no general call
        if not _pattern_general(region[m.end(2):m.end()], False):
            continue
        out.setdefault(src, dst)
    return out


def printed(region: str, rw: dict[str, str], op: str, depth: int = 0) -> bool:
    if printed_by_ctor(region, op) or printed_by_family_arm(region, op):
        return True
    if op in LITERAL_ONLY_OK and printed_by_ctor_any(region, op):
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
