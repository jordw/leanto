# Lane py: pyright --strict over the generated package and the tests, mypy
# --strict over the generated package and its runtime (audit/py F5), every
# generated module imported with warnings as errors, ruff's default rules
# (through the generated ruff.toml, as from a host project's root) and
# `ruff format --check` (the runtime is formatted, the generated ruff.toml
# excludes the rest), pytest, and the runtime's PyPI package built, checked,
# installed from its wheel and used by generated code (tests/packaging/run.sh);
# the printed bodies parse back to their trees (tests/py-ast).
. tests/lanes/lib.sh
need_dir tests/py/gen "the build lane's gen_core job: gen Fixtures --to py (tests/lanes/gen.sh)"
need_dir tests/py/pyonly "the build lane's gen_core job: gen Fixtures.PyOnly --to py (tests/lanes/gen.sh)"
need_dir tests/py/apigen "the build lane's gen_core job: gen Fixtures.ApiJson --to py --json api (tests/lanes/gen.sh)"
step "pyright --strict"
pyright -p tests/py/pyrightconfig.json
step "mypy --strict"
(cd tests/py && mypy --strict --cache-dir /work/.lake/mypy-cache -p gen -p pyonly -p apigen)
step "python -W error (import every generated module)"
(cd tests/py && find gen -name "*.py" ! -name "__init__.py" | sed "s/\.py$//; s|/|.|g" | sort |
  python -W error -c "import importlib, sys; [importlib.import_module(m.strip()) for m in sys.stdin]")
step "ruff check, ruff format --check"
(cd tests/py && ruff check --no-cache gen pyonly apigen && ruff format --check --no-cache gen pyonly)
step "pytest"
(cd tests/py && python -W error -m pytest -q -p no:cacheprovider .)
step "py: the printed function bodies parse back (the ast module) to the trees they were printed from (tests/py-ast, Leanto/Backend/PyAst.lean)"
# generate Fixtures once more with the tree log on (LEANTO_PY_AST_LOG: no effect on the output), then
# parse every function holding a tree and compare it with the tree's canonical form
astd="$S/py-ast"; rm -rf "$astd"; mkdir -p "$astd"
(cd /work/dev && LEANTO_PY_AST_LOG="$astd/ast.log" lake exe leanto gen Fixtures --to py --out "$astd/gen" >/dev/null 2>&1)
python tests/py-ast/check.py "$astd/ast.log" "$astd/gen"
step "the PyPI package: built, installed from its wheel, used by generated code (tests/packaging/run.sh)"
sh tests/packaging/run.sh "$S"
