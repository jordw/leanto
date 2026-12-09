#!/usr/bin/env python3
# The public declarations of one generated Python module, from its syntax
# tree (tests/abi.sh): the module's `__all__`, and every top-level name that
# does not start with `_` (a dunder name of a class too), with signatures,
# annotations and fields; bodies and values are left out. A class prints its
# annotated public fields and its public methods' signatures.
#   python3 tests/abi-print/py.py <file.py>
import ast
import copy
import sys


def public(name):
    return not name.startswith("_") or (name.startswith("__") and name.endswith("__"))


def elided(node):
    # a copy of a def with its body replaced by `...`
    n = copy.copy(node)
    n.body = [ast.Expr(ast.Constant(Ellipsis))]
    return n


def member(stmt):
    if isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name) and public(stmt.target.id):
        n = copy.copy(stmt)
        n.value = None
        return n
    if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)) and public(stmt.name):
        return elided(stmt)
    return None


def top(stmt):
    if isinstance(stmt, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "__all__" for t in stmt.targets):
        return stmt
    if isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
        if stmt.target.id == "__all__":
            return stmt
        if public(stmt.target.id):
            n = copy.copy(stmt)
            n.value = None
            return n
        return None
    if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
        return elided(stmt) if public(stmt.name) else None
    if isinstance(stmt, ast.ClassDef):
        if not public(stmt.name):
            return None
        n = copy.copy(stmt)
        members = [m for m in (member(s) for s in stmt.body) if m is not None]
        n.body = members or [ast.Expr(ast.Constant(Ellipsis))]
        return n
    if isinstance(stmt, ast.TypeAlias) and public(stmt.name.id):
        return stmt
    return None


def main():
    with open(sys.argv[1], encoding="utf-8") as f:
        tree = ast.parse(f.read(), sys.argv[1])
    for stmt in tree.body:
        node = top(stmt)
        if node is not None:
            print(ast.unparse(node))


if __name__ == "__main__":
    main()
