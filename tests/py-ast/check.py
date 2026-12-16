#!/usr/bin/env python3
"""Every Python function leanto printed is the text of the tree it was printed
from (Leanto/Backend/PyAst.lean): parse the generated files with Python's own
parser (the `ast` module) and compare each function holding a tree with the
canonical form leanto logged for it, the same function printed with every hole
of every spelling in parentheses. `ast` drops parentheses, so the two syntax
trees are equal exactly when no precedence the printer relied on to leave a
parenthesis out regroups an expression (up to the grouping of a chain of
`and`s or `or`s, which `ast` flattens: `Flatten`).

Usage: python3 tests/py-ast/check.py <log> <generated dir>
The log (LEANTO_PY_AST_LOG) has one JSON object per line:
{"name": <Lean name>, "file": <path>, "fn": <Python function>, "canon": <its text, canonical>}.
"""

import ast
import json
import sys
from pathlib import Path


class Flatten(ast.NodeTransformer):
    """`a or b or c` is one `BoolOp` to Python's parser, `(a or b) or c` two:
    flatten nested `and`s and `or`s (each is associative: the same operands
    are evaluated in the same order, and the same one is the result)."""

    def visit_BoolOp(self, node: ast.BoolOp) -> ast.AST:
        self.generic_visit(node)
        values: list[ast.expr] = []
        for v in node.values:
            if isinstance(v, ast.BoolOp) and type(v.op) is type(node.op):
                values.extend(v.values)
            else:
                values.append(v)
        node.values = values
        return node


def dump(f: ast.FunctionDef) -> str:
    return ast.dump(Flatten().visit(f))


def functions(tree: ast.Module) -> dict[str, ast.FunctionDef]:
    return {d.name: d for d in tree.body if isinstance(d, ast.FunctionDef)}


def selftest() -> None:
    """The comparison catches a regrouped expression (`a + b * c` printed for
    the tree `(a + b) * c`) and sees through a parenthesised `or` chain."""
    printed = functions(ast.parse("def f(a, b, c):\n    return a + b * c\n"))["f"]
    regrouped = functions(ast.parse("def f(a, b, c):\n    return ((a) + (b)) * (c)\n"))["f"]
    same = functions(ast.parse("def f(a, b, c):\n    return (a) + ((b) * (c))\n"))["f"]
    assert dump(printed) != dump(regrouped), "a regrouped expression was not caught"
    assert dump(printed) == dump(same), "parentheses changed the syntax tree"
    ors = functions(ast.parse("def f(a, b, c):\n    return a or b or c\n"))["f"]
    ors2 = functions(ast.parse("def f(a, b, c):\n    return ((a) or (b)) or (c)\n"))["f"]
    assert dump(ors) == dump(ors2), "an or chain was not flattened"


def main() -> int:
    selftest()
    if len(sys.argv) != 3:
        print("usage: check.py <log> <generated dir>", file=sys.stderr)
        return 2
    root = Path(sys.argv[2])
    files: dict[str, dict[str, ast.FunctionDef]] = {}
    n = bad = 0
    verdicts: dict[str, int] = {}
    for line in Path(sys.argv[1]).read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        rec = json.loads(line)
        name, file, fn, canon = rec["name"], rec["file"], rec["fn"], rec["canon"]
        if file not in files:
            files[file] = functions(ast.parse((root / file).read_text(encoding="utf-8"), file))
        printed = files[file].get(fn)
        n += 1
        verdicts[rec.get("verdict", "?")] = verdicts.get(rec.get("verdict", "?"), 0) + 1
        if printed is None:
            print(f"{name}: no function {fn} in {file}")
            bad += 1
            continue
        try:
            want = functions(ast.parse(canon, f"<canonical {fn}>")).get(fn)
        except SyntaxError as e:
            print(f"{name} ({fn} in {file}): the canonical form does not parse: {e}")
            bad += 1
            continue
        if want is None or dump(want) != dump(printed):
            bad += 1
            if bad <= 20:
                print(f"{name} ({fn} in {file}): the printed function is not the tree's")
                print("  canonical:\n" + canon)
                print("  printed:\n" + ast.unparse(printed))
    print(f"py-ast: {n} function bodies parsed back, {bad} differ from their trees"
          f" (trees checked against the IR they were built from: {verdicts})")
    return 1 if bad or n == 0 else 0


if __name__ == "__main__":
    sys.exit(main())
