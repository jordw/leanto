from genpy.tests.fixtures.small.fixtures.callbacks_dead import unused_let, one_branch


log: list[str] = []


def f(x: int) -> int:
    log.append(f"f {x}")
    return 3 * x + 1


def h(a: int, b: int) -> int:
    log.append(f"h {a} {b}")
    return 10 * a + b


def p(x: int) -> bool:
    log.append(f"p {x}")
    return x % 2 == 0


def report(what: str, value: str) -> None:
    print(f"{what} {value} | {'; '.join(log)}")
    log.clear()


def main() -> None:
    report("unusedLet small", str(unused_let(f, 4)))
    report("unusedLet large", str(unused_let(f, 8)))
    report("oneBranch even", str(one_branch(p, f, 2)))
    report("oneBranch odd", str(one_branch(p, f, 3)))


if __name__ == "__main__":
    main()
