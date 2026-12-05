"""pytest plugin: wraps every public function of the generated package so
that a result containing a Python `list` (a private builder from `rt.own`,
`rt.rev_own` or `rt.stack_new`, typed as a tuple) fails the test. A leaked
builder compares unequal to the tuple Lean's value is (`[1] != (1,)`),
is unhashable, and can be changed later by the code that still holds it.

    cd tests/py && python3 -m pytest -q -p leakcheck_plugin  (PYTHONPATH=audit/py)"""
import dataclasses, functools, importlib, pkgutil, sys
from collections.abc import Mapping

def _lists(v, path="result", seen=None, depth=0):
    if depth > 50:
        return None
    if isinstance(v, list):
        return path
    if isinstance(v, tuple):
        for i, x in enumerate(v[:200]):
            r = _lists(x, f"{path}[{i}]", seen, depth + 1)
            if r: return r
    elif dataclasses.is_dataclass(v) and not isinstance(v, type):
        for f in dataclasses.fields(v):
            r = _lists(getattr(v, f.name), f"{path}.{f.name}", seen, depth + 1)
            if r: return r
    elif isinstance(v, Mapping):
        for k in list(v)[:200]:
            r = _lists(k, f"{path}<key>", seen, depth + 1) or _lists(v[k], f"{path}[{k!r}]", seen, depth + 1)
            if r: return r
    return None

leaks = []
def _wrap(mod, name, f):
    @functools.wraps(f)
    def g(*a, **k):
        r = f(*a, **k)
        p = _lists(r)
        if p:
            leaks.append(f"{mod.__name__}.{name}: {p} is a list")
            raise AssertionError(f"leaked builder: {mod.__name__}.{name}: {p} is a list")
        return r
    return g

def pytest_configure(config):
    sys.setrecursionlimit(20000)  # the wrappers add a frame per call
    import gen
    for m in pkgutil.walk_packages(gen.__path__, "gen."):
        mod = importlib.import_module(m.name)
        for name in getattr(mod, "__all__", []):
            f = getattr(mod, name, None)
            if callable(f) and not isinstance(f, type) and getattr(f, "__module__", "") == mod.__name__:
                setattr(mod, name, _wrap(mod, name, f))

def pytest_unconfigure(config):
    print(f"\nleakcheck: {len(set(leaks))} distinct leaks", *sorted(set(leaks))[:20], sep="\n  ")
