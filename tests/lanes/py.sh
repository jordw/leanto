# Lane py: pyright --strict over the generated package and the tests, every
# generated module imported with warnings as errors, pytest.
. tests/lanes/lib.sh
step "pyright --strict"
pyright -p tests/py/pyrightconfig.json
step "python -W error (import every generated module)"
(cd tests/py && find gen -name "*.py" ! -name "__init__.py" | sed "s/\.py$//; s|/|.|g" | sort |
  python -W error -c "import importlib, sys; [importlib.import_module(m.strip()) for m in sys.stdin]")
step "pytest"
(cd tests/py && python -W error -m pytest -q -p no:cacheprovider .)
