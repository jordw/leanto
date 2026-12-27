from genpy.tests.fixtures.small.fixtures.callbacks_decide import at_least, count, same, within

# the functions of Answers.lean, each counting its calls; the same lines
calls = 0


def score(x: int) -> int:
    global calls
    calls += 1
    return 3 * x + 1


def name(n: int) -> str:
    global calls
    calls += 1
    return f"n{n}"


def report(what: str, value: bool | int) -> None:
    global calls
    print(f"{what} {str(value).lower()} calls {calls}")
    calls = 0


report("atLeast", at_least(score, 10, 3))
report("atLeast not", at_least(score, 11, 3))
report("within", within(score, 4, 9, 1, 3))
report("within not", within(score, 5, 9, 1, 3))
report("same", same(name, 12, "n12"))
report("same not", same(name, 12, "n1"))
report("count", count(score, 5, (1, 2, 3, 4)))
