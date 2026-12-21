from typing import Any

from genpy.tests.fixtures.small.fixtures.callbacks import label, pick, shift, sum_mapped, twice


def bad(name: str, run: Any) -> None:
    # A host that breaks the callback's type. Generated code must stop with an error; returning is the bug.
    try:
        r = run()
        print(f"WRONG {name}: returned {type(r).__name__} {r!r}")
    except Exception:
        print(f"ok {name}: error")


bad("nat negative", lambda: twice(lambda x: -1, 5))
bad("nat sum negative", lambda: sum_mapped(lambda x: -1, (1, 2)))
bad("nat a float", lambda: twice(lambda x: 1.5, 5))
bad("nat a bool", lambda: twice(lambda x: True, 5))
bad("bool an int", lambda: pick(lambda x: 1, 4, 7))
bad("bool a string", lambda: pick(lambda x: "no", 4, 7))
bad("string a number", lambda: label(lambda x: 5, 1))
bad("string a lone surrogate", lambda: label(lambda x: "\ud800", 1))
bad("int a float", lambda: shift(lambda x: 2.5, "v=", 1))
