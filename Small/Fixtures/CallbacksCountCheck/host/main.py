from genpy.small.fixtures.callbacks import combine, iterate, label, pick, shift, sum_mapped, twice

# the functions of CallbacksCheck, each counting its calls; the same lines as Answers.lean
calls = 0


def f(x: int) -> int:
    global calls
    calls += 1
    return 3 * x + 1


def g(a: int, b: int) -> int:
    global calls
    calls += 1
    return 10 * a + b


def even(x: int) -> bool:
    global calls
    calls += 1
    return x % 2 == 0


def name(n: int) -> str:
    global calls
    calls += 1
    return f"n{n}"


def neg(x: int) -> int:
    global calls
    calls += 1
    return 7 - x


def report(what: str, value: str) -> None:
    global calls
    print(f"{what} {value} calls {calls}")
    calls = 0


def lean(b: bool) -> str:
    return "true" if b else "false"


report("twice", f"{twice(f, 5)}")
report("combine", f"{combine(g, 2, 3)}")
report("pick", f"{pick(even, 4, 7)}{pick(even, 5, 7)}")
report("label", label(name, 12))
report("sumMapped", f"{sum_mapped(f, (1, 2, 3, 4))}")
report("iterate", f"{iterate(f, 4, 1)}")
report("shift", shift(neg, "v=", 10))
report("shift negative", shift(neg, "v=", 30))
