from genpy.tests.fixtures.small.fixtures.callbacks import combine, iterate, label, pick, shift, sum_mapped, twice


# the same functions as Answers.lean's: f x = 3 x + 1, g a b = 10 a + b, even, name n = "n" ++ n, neg x = 7 - x
def f(x: int) -> int:
    return 3 * x + 1


def g(a: int, b: int) -> int:
    return 10 * a + b


def even(x: int) -> bool:
    return x % 2 == 0


def name(n: int) -> str:
    return f"n{n}"


def neg(x: int) -> int:
    return 7 - x


def main() -> None:
    print(f"twice {twice(f, 5)}")
    print(f"combine {combine(g, 2, 3)}")
    print(f"pick {pick(even, 4, 7)} {pick(even, 5, 7)}")
    print(f"label {label(name, 12)}")
    print(f"sumMapped {sum_mapped(f, (1, 2, 3, 4))}")
    print(f"iterate {iterate(f, 4, 1)}")
    print(f"shift {shift(neg, 'v=', 10)} {shift(neg, 'v=', 3)}")


if __name__ == "__main__":
    main()
