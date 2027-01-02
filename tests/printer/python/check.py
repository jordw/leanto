"""What a Python printer writes, against Python's own parser (ast.parse, tokenize), compiler and, for some, run.

    python check.py < <lines>        each tree is what Python finds in its text
    python check.py -show < <lines>  what Python finds in each text

A line is {"id", "kind", "text", "tree"}. Of the kind "body", text is a function's body and tree the list of its statements; of "file", text
is a whole file; of "runtime", some of rt.py (what is imported at its start is left aside). A file's line has its "comments", those after the
imports. With "load", Python also has to compile the text, and to leave every name in it as it is (a class changes one that starts with two
underscores). With "value", the body is run, and has to return that: {"str": [characters]}, {"num": digits} or {"hex": digits}. A line
{"keywords": [...]} has to name Python's. A last line {"end": n} says how many trees there were before it. Lines with "fault" hold what a
printer with that fault writes: a line before them names all faults, and each has to have a text that is not read as its tree.

The JSON of a tree is what `ast` has for it, without what is only where it was written:

    ["id", x]  ["const", "True" | "False" | "None" | "..."]  ["int", hexadecimal digits]  ["str", s]
    ["attr", e, name]  ["sub", e, i]  ["slice", low, high, step]  ["tup", [e]]  ["list", [e]]  ["call", f, [e], [[name, e]]]
    ["un", "not" | "-" | "*", e]  ["bin", op, a, b]  ["bool", "and" | "or", [e]]  ["cmp", op, a, b]  ["if", q, a, b]  ["lambda", [name], e]

    ["ann", e, type, e | null]  ["set", e, e]  ["ret", e | null]  ["raise", e, cause | null]  ["cont"]  ["while", q, body]
    ["for", e, e, body]  ["if", q, body, orelse]  ["expr", e]  ["try", body, [class], handler]  ["doc", [line]]

    ["module", [statement]]  ["from", points, module | null, [[name, as | null]]]  ["import", name]  ["type", name, [parameter], type]
    ["class", name, [parameter], [base], [decorator], doc | null, body]
    ["def", name, [parameter], [[name, type | null]], [name, type] | null, [decorator], result | null, doc | null, body]

A body is without a `pass` that is all there is. Anything else is ["other", what], which no tree is.
"""

import ast
import io
import json
import keyword
import sys
import tokenize
import types
import warnings
from typing import Any

warnings.simplefilter("ignore")
BIN = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "//", ast.Mod: "%", ast.BitAnd: "&", ast.BitXor: "^", ast.RShift: ">>",
       ast.BitOr: "|", ast.Div: "/", ast.LShift: "<<", ast.Pow: "**", ast.MatMult: "@"}
CMP = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Is: "is", ast.IsNot: "is not",
       ast.In: "in", ast.NotIn: "not in"}
UN = {ast.Not: "not", ast.USub: "-"}
# (to go down a tree here, and to write and read its JSON: Python's compiler has a limit of its own)
sys.setrecursionlimit(100_000)


def other(x: Any) -> Any:
    return ["other", type(x).__name__]


def expr(e: Any) -> Any:
    match e:
        case None:
            return None
        case ast.Name(x):
            return ["id", x]
        case ast.Starred(v):
            return ["un", "*", expr(v)]
        case ast.Constant(v):
            if v is True or v is False or v is None:
                return ["const", str(v)]
            if v is Ellipsis:
                return ["const", "..."]
            if type(v) is int:
                return ["int", format(v, "x")]
            if type(v) is str:
                return ["str", v]
        case ast.Attribute(v, f):
            return ["attr", expr(v), f]
        case ast.Subscript(v, i):
            return ["sub", expr(v), expr(i)]
        case ast.Slice():
            return ["slice", expr(e.lower), expr(e.upper), expr(e.step)]
        case ast.Tuple(es):
            return ["tup", [expr(x) for x in es]]
        case ast.List(es):
            return ["list", [expr(x) for x in es]]
        case ast.Call(f, args, kws):
            if all(k.arg is not None for k in kws):
                return ["call", expr(f), [expr(a) for a in args], [[k.arg, expr(k.value)] for k in kws]]
        case ast.UnaryOp(op, v) if type(op) in UN:
            return ["un", UN[type(op)], expr(v)]
        case ast.BinOp(a, op, b) if type(op) in BIN:
            return ["bin", BIN[type(op)], expr(a), expr(b)]
        case ast.BoolOp(op, vs):
            return ["bool", "and" if isinstance(op, ast.And) else "or", [expr(v) for v in vs]]
        case ast.Compare(a, [op], [b]):
            return ["cmp", CMP[type(op)], expr(a), expr(b)]
        case ast.IfExp(q, a, b):
            return ["if", expr(q), expr(a), expr(b)]
        case ast.Lambda(a, b):
            if not (a.posonlyargs or a.vararg or a.kwonlyargs or a.kwarg or a.defaults):
                return ["lambda", [x.arg for x in a.args], expr(b)]
    return other(e)


def body(ss: list[ast.stmt]) -> Any:
    if len(ss) == 1 and isinstance(ss[0], ast.Pass):
        return []
    return [stmt(s) for s in ss]


def doc_of(e: ast.Expr) -> list[str] | None:
    """The lines of a docstring, without the indentation that it is written with."""
    if not (isinstance(e.value, ast.Constant) and type(e.value.value) is str):
        return None
    lines = e.value.value.split("\n")
    if len(lines) > 1:
        indent = " " * e.col_offset
        if lines.pop() != indent:
            return None
        if not all(l == "" or l.startswith(indent) for l in lines[1:]):
            return None
        lines[1:] = [l[len(indent):] for l in lines[1:]]
    return lines


def split_doc(ss: list[ast.stmt]) -> tuple[Any, list[ast.stmt]]:
    if ss and isinstance(ss[0], ast.Expr):
        d = doc_of(ss[0])
        if d is not None:
            return d, ss[1:]
    return None, ss


def param(a: ast.arg) -> Any:
    return [a.arg, expr(a.annotation)]


def type_params(ps: list[Any]) -> Any:
    return [p.name if isinstance(p, ast.TypeVar) and p.bound is None else other(p) for p in ps]


def stmt(s: Any) -> Any:
    match s:
        case ast.AnnAssign(target, t, v) if s.simple:
            return ["ann", expr(target), expr(t), expr(v)]
        case ast.Assign([target], v):
            return ["set", expr(target), expr(v)]
        case ast.Return(v):
            return ["ret", expr(v)]
        case ast.Raise(e, cause):
            return ["raise", expr(e), expr(cause)]
        case ast.Continue():
            return ["cont"]
        case ast.While(q, b, []):
            return ["while", expr(q), body(b)]
        case ast.For(x, e, b, []):
            return ["for", expr(x), expr(e), body(b)]
        case ast.If(q, a, b):
            return ["if", expr(q), body(a), body(b)]
        case ast.Expr(e):
            return ["expr", expr(e)]
        case ast.Try(b, [h], [], []) if h.name is None and h.type is not None:
            cs = h.type.elts if isinstance(h.type, ast.Tuple) else [h.type]
            return ["try", body(b), [expr(c) for c in cs], body(h.body)]
        case ast.ImportFrom(module, names, level):
            return ["from", level, module, [[a.name, a.asname] for a in names]]
        case ast.Import([a]) if a.asname is None:
            return ["import", a.name]
        case ast.TypeAlias(name, ps, t):
            return ["type", name.id, type_params(ps), expr(t)]
        case ast.ClassDef(name=name, bases=bases, keywords=[], body=b, decorator_list=ds):
            d, rest = split_doc(b)
            return ["class", name, type_params(s.type_params), [expr(x) for x in bases], [expr(x) for x in ds], d, body(rest)]
        case ast.FunctionDef(name=name, args=a, body=b, decorator_list=ds, returns=r):
            if not (a.posonlyargs or a.kwonlyargs or a.kwarg or a.defaults):
                d, rest = split_doc(b)
                rest_of = None if a.vararg is None else param(a.vararg)
                return ["def", name, type_params(s.type_params), [param(x) for x in a.args], rest_of, [expr(x) for x in ds], expr(r), d,
                        body(rest)]
    return other(s)


def parsed(kind: str, text: str, comments: bool) -> tuple[Any, list[str] | None]:
    """What Python finds in a text, and the comments after its imports."""
    m = ast.parse(text)
    imports = [s for s in m.body if isinstance(s, (ast.Import, ast.ImportFrom))]
    if kind == "body":
        tree: Any = body(m.body)
    elif kind == "runtime":
        rest = m.body
        d, _ = split_doc(rest)
        if d is not None and len(rest) > 1 and isinstance(rest[1], (ast.Import, ast.ImportFrom)):
            rest = rest[1:]
        while rest and isinstance(rest[0], (ast.Import, ast.ImportFrom)):
            rest = rest[1:]
        tree = ["module", [["doc", doc_of(s)] if isinstance(s, ast.Expr) else stmt(s) for s in rest]]
    else:
        tree = ["module", [stmt(s) for s in m.body]]
    if not comments:
        return tree, None
    after = max((s.end_lineno or 0 for s in imports), default=0)
    found = []
    for t in tokenize.generate_tokens(io.StringIO(text).readline):
        if t.type == tokenize.COMMENT and t.start[0] > after:
            found.append("" if t.string == "#" else t.string[2:] if t.string.startswith("# ") else "not as comments are: " + t.string)
    return tree, found


def in_function(text: str) -> str:
    return "def f(x):\n" + "".join("    " + l + "\n" for l in text.split("\n")) if text else "def f(x):\n    pass\n"


def check_names(code: types.CodeType, inside: str | None = None) -> None:
    """A class changes a name in it that starts with two underscores: `__x` is `_C__x`."""
    if inside is not None:
        for n in (*code.co_names, *code.co_varnames, *code.co_freevars, *code.co_cellvars):
            if n.startswith("_" + inside + "__"):
                raise ValueError("a class changes the name " + n)
    for c in code.co_consts:
        if isinstance(c, types.CodeType):
            # (a class's own body is the one whose qualified name ends in its name and that stores __qualname__)
            is_class = "__qualname__" in c.co_names
            check_names(c, c.co_name.lstrip("_") if is_class else inside)


def load(line: dict[str, Any]) -> None:
    text = in_function(line["text"]) if line["kind"] == "body" else line["text"]
    check_names(compile(text, "f.py", "exec", dont_inherit=True))


def value_of(line: dict[str, Any]) -> Any:
    names: dict[str, Any] = {}
    exec(compile(in_function(line["text"]), "f.py", "exec", dont_inherit=True), names)
    x = type("X", (), {})()
    v = names["f"](x)
    return v


def same_value(v: Any, want: dict[str, Any]) -> bool:
    match want:
        case {"str": cs}:
            return type(v) is str and [ord(c) for c in v] == cs
        case {"num": d}:
            return type(v) is int and str(v) == d
        case {"hex": d}:
            return type(v) is int and v == int(d, 16)
    return False


def run(line: dict[str, Any]) -> str | None:
    """None, or why running the body doesn't give its value. A member of a number is asked for by name: `(5).numerator` is 5."""
    try:
        v = value_of(line)
    except Exception as e:
        return f"running it raises {type(e).__name__}: {e}"
    return None if same_value(v, line["value"]) else f"running it gives {str(v)[:200]!r}, not {str(line['value'])[:200]}"


def main() -> int:
    show = "-show" in sys.argv[1:]
    count, runs, loads, failed, end, faulty = 0, 0, 0, 0, -1, 0
    faults: list[str] | None = None
    harmless: dict[str, str] = {}
    found: set[str] = set()

    def fail(message: str) -> None:
        nonlocal failed
        failed += 1
        if failed <= 12:
            print(message[:1500], file=sys.stderr)

    # (the numbers of a text are parsed with Python's own limit; what is printed of one here is not held to it)
    for raw in sys.stdin.buffer:
        try:
            line = json.loads(raw)
        except ValueError as e:
            fail(f"line {count + 1} is no JSON: {e}")
            break
        if "end" in line:
            end = line["end"]
            continue
        if "faults" in line:
            faults, harmless = line["faults"], line["harmless"]
            continue
        if "keywords" in line:
            if sorted(line["keywords"]) != sorted(keyword.kwlist):
                fail(f"Python's keywords are {keyword.kwlist}")
            continue
        count += 1
        comments = "comments" in line
        try:
            tree, found_comments = parsed(line["kind"], line["text"], comments)
            error = None
        except (SyntaxError, ValueError, RecursionError, MemoryError, tokenize.TokenError) as e:
            tree, found_comments, error = None, None, f"{type(e).__name__}: {e}"
        if show:
            print(repr(line["text"]), "\n ", error or json.dumps(tree))
            continue
        if "fault" in line:
            faulty += 1
            if error or tree != line["tree"] or (comments and found_comments != line["comments"]):
                found.add(line["fault"])
            elif "value" in line and run(line) is not None:
                found.add(line["fault"])
            continue
        what = line["id"]
        if error:
            fail(f"{what}: {error}\n{line['text'][:1000]}")
            continue
        if tree != line["tree"]:
            fail(f"{what}: another tree\n{line['text'][:400]}\nthe tree  {json.dumps(line['tree'])[:500]}\nPython reads {json.dumps(tree)[:500]}")
            continue
        if comments and found_comments != line["comments"]:
            fail(f"{what}: other comments\n{line['text'][:400]}\nthe tree  {line['comments']}\nPython reads {found_comments}")
            continue
        if line.get("load"):
            loads += 1
            try:
                load(line)
            except (SyntaxError, ValueError, RecursionError, MemoryError) as e:
                fail(f"{what}: taken, and Python doesn't compile it: {type(e).__name__}: {e}\n{line['text'][:600]}")
                continue
        if "value" in line:
            runs += 1
            why = run(line)
            if why:
                fail(f"{what}: {why}\n{line['text'][:600]}")
    if show:
        return 0
    if end != count:
        fail(f"the trees broke off: {count} lines, and the last says {end}")
    if count == 0:
        fail("no trees")
    if faults is None:
        print(f"printer python: {count} trees, {loads} compiled, {runs} run; {failed} failures")
    else:
        missed = [f for f in faults if f not in found and f not in harmless]
        for f in faults:
            if f in found and f in harmless:
                fail(f'the fault "{f}" is listed as harmless, and was found')
        if missed:
            fail("faults that were not found: " + "; ".join(missed))
        known = [f for f in faults if f not in found and f in harmless]
        print(f"printer python faults: {len(faults) - len(missed) - len(known)} of {len(faults)} faults found; not found, and harmless: "
              f"{', '.join(known)}; {faulty} faulty texts; {failed} failures")
    return 1 if failed else 0


sys.exit(main())
