"""Whether Python's own parser reads as leanto does: each line of the file is a text and the tree that leanto read it as
(tests/fixtures/small/ReadPy.lean), or null, which says nothing. `read.py <file> <n>`: at least n have to be read by both."""

import ast
import json
import sys
import unicodedata
import warnings
from typing import Any

warnings.simplefilter("ignore")
BIN = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "//", ast.Mod: "%", ast.BitAnd: "&", ast.BitXor: "^", ast.RShift: ">>"}
CMP = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}


# Of a whole file, a class that is asked for by its name is one's name.
named = False


class Other(Exception):
    """Something that leanto has no tree for."""


def path(e: ast.expr) -> str:
    match e:
        case ast.Name(x):
            return x
        case ast.Attribute(v, f):
            return path(v) + "." + f
    raise Other(ast.dump(e))


def compare(a: ast.expr, op: ast.cmpop, b: ast.expr) -> Any:
    no = isinstance(op, (ast.IsNot, ast.NotIn))
    match a, op, b:
        case ast.Call(ast.Name("type"), [e], []), ast.Is() | ast.IsNot(), _:
            r = ["isA", expr(e), [path(b)], None]
        case _, ast.Is() | ast.IsNot(), ast.Constant(None):
            r = ["isNull", expr(a)]
        case _, ast.In() | ast.NotIn(), ast.Tuple(es):
            r = ["call", ["id", "in"], [expr(a), *map(expr, es)]]
        case _ if type(op) in CMP:
            return ["bin", CMP[type(op)], expr(a), expr(b)]
        case _:
            raise Other("comparison")
    return ["un", "!", r] if no else r


def expr(e: ast.expr) -> Any:
    match e:
        case ast.Constant(None | True | False):
            return ["id", str(e.value)]
        case ast.Constant(int(n)):
            return ["int", str(n)]
        case ast.Constant(str(s)):
            return ["str", s]
        case ast.Attribute(ast.Name("rt"), f):
            return ["id", "rt." + f]
        case ast.Name(x):
            return ["id", x]
        case ast.Attribute(v, f):
            return ["mem", expr(v), f]
        case ast.UnaryOp(ast.Not(), v):
            return ["un", "!", expr(v)]
        case ast.UnaryOp(ast.USub(), v):
            return ["un", "-", expr(v)]
        case ast.BinOp(a, op, b) if type(op) in BIN:
            return ["bin", BIN[type(op)], expr(a), expr(b)]
        case ast.BoolOp(op, es):
            r = expr(es[0])
            for x in es[1:]:
                r = ["bin", "&&" if isinstance(op, ast.And) else "||", r, expr(x)]
            return r
        case ast.Compare(a, [op], [b]):
            return compare(a, op, b)
        case ast.Compare(a, [ast.LtE(), ast.LtE()], [b, c]):
            return ["bin", "&&", ["bin", "<=", expr(a), expr(b)], ["bin", "<=", expr(b), expr(c)]]
        case ast.IfExp(q, a, b):
            return ["cond", expr(q), expr(a), expr(b)]
        case ast.Call(ast.Name("isinstance"), [v, c], []):
            return ["isA", expr(v), [path(x) for x in c.elts] if isinstance(c, ast.Tuple) else [path(c)], None]
        case ast.Call(ast.Attribute(ast.Name("rt"), "bad_types"), [v, ast.Name(c)], []) if named:
            return ["call", ["id", "rt.bad_types"], [expr(v), ["str", c]]]
        case ast.Call(f, args, []):
            return ["call", expr(f), [expr(a) for a in args]]
        case ast.Subscript(v, ast.Slice(i, j, None)) if i and j:
            return ["slice", expr(v), expr(i), expr(j)]
        case ast.Subscript(v, i):
            return ["idx", expr(v), expr(i)]
        case ast.Tuple(es):
            return ["tup", [expr(x) for x in es]]
        case ast.Lambda(ast.arguments([], [a], None, [], [], None, []), b):
            return ["obj", "lambda", [[a.arg, expr(b)]]]
    raise Other(ast.dump(e))


def typ(e: ast.expr | None, text: str) -> str:
    assert e
    out, inside = "", False
    for c in ast.get_source_segment(text, e) or "":
        inside ^= c == '"'
        out += c if inside or not c.isspace() else ""
    return out


def body(ss: list[ast.stmt], text: str) -> list[Any]:
    out: list[Any] = []
    for s in ss:
        match s:
            case ast.Pass():
                pass
            case ast.Return(e) if e:
                out.append(["ret", expr(e)])
            case ast.Continue():
                out.append(["cont"])
            case ast.While(ast.Constant(True), b, []):
                out.append(["loop", body(b, text)])
            case ast.If(q, a, b):
                out.append(["if", expr(q), body(a, text), body(b, text)])
            case ast.Assign([ast.Name(x)], e):
                out.append(["set", x, expr(e)])
            case ast.AnnAssign(ast.Name(x), t, e, 1):
                out.append(["decl", x, typ(t, text), expr(e) if e else None])
            case ast.Raise(e, None) if e:
                out.append(["run", ["call", ["id", "raise"], [expr(e)]]])
            case _:
                raise Other(ast.dump(s))
    return out


def text_of(ss: list[ast.stmt]) -> list[ast.stmt]:
    """Without the string that says what a function does."""
    return ss[1:] if ss and isinstance(ss[0], ast.Expr) and isinstance(ss[0].value, ast.Constant) and isinstance(ss[0].value.value, str) else ss


def names(ss: list[Any]) -> tuple[set[str], list[str]]:
    """The names that statements give a value, and those that they only annotate."""
    given: set[str] = set()
    noted: list[str] = []
    for s in ss:
        if s[0] == "set" or (s[0] == "decl" and s[3] is not None):
            given.add(s[1])
        elif s[0] == "decl":
            noted.append(s[1])
        for b in s[1:] if s[0] == "loop" else s[2:] if s[0] == "if" else []:
            g, n = names(b)
            given |= g
            noted += n
    return given, noted


def runs(ss: list[Any]) -> list[Any]:
    """Without the annotations that have no value: they do nothing when the function runs."""
    out: list[Any] = []
    for s in ss:
        if s[0] == "loop":
            out.append(["loop", runs(s[1])])
        elif s[0] == "if":
            out.append(["if", s[1], runs(s[2]), runs(s[3])])
        elif s[0] != "decl" or s[3] is not None:
            out.append(s)
    return out


def top(s: ast.stmt, text: str, decorated: bool) -> Any:
    match s:
        case ast.FunctionDef(name, ast.arguments([], ps, None, [], [], None, []), b, [], r) if r and not s.type_params:
            given, noted = names(body(text_of(b), text))
            if not set(noted) <= given or len(set(noted)) != len(noted) or set(noted) & {p.arg for p in ps}:
                raise Other("a name that is annotated twice, or never has a value")
            return ["def", name, [[p.arg, typ(p.annotation, text)] for p in ps], runs(body(text_of(b), text))]
        case ast.ClassDef(name, [], [], b, ds):
            if [ast.dump(d) for d in ds] != ([ast.dump(ast.parse("rt.record", mode="eval").body)] if decorated else []):
                raise Other("decorators")
            fields: list[str] = []
            checks: list[Any] = []
            for i, f in enumerate(b):
                match f:
                    case ast.Pass():
                        pass
                    case ast.AnnAssign(ast.Name(x), _, None, 1):
                        fields.append(x)
                    case ast.FunctionDef("__post_init__", ast.arguments([], [ast.arg("self", None)], None, [], [], None, []), c, [], ast.Constant(None)) if i == len(b) - 1:
                        checks = body(c, text)
                    case _:
                        raise Other(ast.dump(f))
            return ["class", name, fields, checks]
    raise Other(ast.dump(s))


def whole(text: str) -> list[Any]:
    global named
    fns: list[Any] = []
    classes: list[Any] = []
    named = True
    for s in ast.parse(text).body:
        match s:
            case ast.FunctionDef():
                fns.append(top(s, text, True))
            case ast.ClassDef():
                classes.append(top(s, text, True))
            case ast.TypeAlias():
                pass
            case ast.Assign([ast.Name("__all__")], ast.List(es)) if all(isinstance(e, ast.Constant) and isinstance(e.value, str) for e in es):
                pass
            case ast.ImportFrom("__future__" | "typing", _, 0) | ast.ImportFrom(None, [ast.alias("rt", None)], 1) | ast.Import([ast.alias("collections.abc", None)]):
                pass
            case _:
                raise Other(ast.dump(s))
    return fns + classes


def main() -> None:
    both = only_python = only_leanto = wrong = 0
    with open(sys.argv[1], encoding="utf-8") as lines:
        for line in lines:
            x = json.loads(line)
            if "kept" in x:
                if unicodedata.normalize("NFKC", x["kept"]) != x["kept"] or not ("a" + x["kept"]).isidentifier():
                    sys.exit("Python has another name for one of the characters that leanto takes")
                continue
            text, tree = x["text"], x["tree"]
            global named
            named = False
            try:
                compile(text, "f", "exec", flags=ast.PyCF_ONLY_AST)
                if text.startswith(("def f", "class C")) and "\ndef " not in text and "\n@" not in text and "\nclass " not in text and tree and not isinstance(tree[0], list):
                    got = top(ast.parse(text).body[0], text, False)
                    if len(ast.parse(text).body) != 1:
                        raise Other("more")
                else:
                    got = whole(text) if tree is not None else None
            except Other as e:
                got = str(e)
            except (SyntaxError, ValueError) as e:
                only_leanto += tree is not None
                if tree is not None and only_leanto < 6:
                    print(f"only leanto reads it ({e}):\n{text}\n", file=sys.stderr)
                continue
            if tree is None:
                only_python += 1
            elif got == tree:
                both += 1
            else:
                wrong += 1
                if wrong < 6:
                    print(f"{text}\nPython: {json.dumps(got)}\nleanto: {json.dumps(tree)}\n", file=sys.stderr)
    print(f"Python's parser reads {both} texts as leanto does ({only_python} only Python reads, {only_leanto} only leanto)")
    if wrong or only_leanto or both < int(sys.argv[2]):
        sys.exit(f"{wrong} differ, {only_leanto} aren't Python")


main()
