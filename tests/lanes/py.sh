# Lane py: pyright --strict over the generated package and the tests, mypy
# --strict over the generated package and its runtime (audit/py F5), every
# generated module imported with warnings as errors, pytest.
. tests/lanes/lib.sh
step "pyright --strict"
pyright -p tests/py/pyrightconfig.json
step "mypy --strict"
(cd tests/py && mypy --strict --cache-dir /work/.lake/mypy-cache -p gen -p pyonly)
step "python -W error (import every generated module)"
(cd tests/py && find gen -name "*.py" ! -name "__init__.py" | sed "s/\.py$//; s|/|.|g" | sort |
  python -W error -c "import importlib, sys; [importlib.import_module(m.strip()) for m in sys.stdin]")
step "pytest"
(cd tests/py && python -W error -m pytest -q -p no:cacheprovider .)
