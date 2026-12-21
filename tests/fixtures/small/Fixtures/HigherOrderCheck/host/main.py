from genpy.tests.fixtures.small.fixtures.higher_order import (
    iterated,
    iterated_def,
    nested,
    with_chosen,
    with_def,
    with_lambda,
    with_partial,
    with_two,
)


def main() -> None:
    for x in [0, 3, 7]:
        print(f"withDef={with_def(x)}")
        print(f"withLambda={with_lambda(x)}")
        print(f"withTwo={with_two(x)}")
        print(f"nested={nested(x)}")
    for x, k in [(2, 5), (0, 4)]:
        print(f"withPartial={with_partial(x, k)}")
    for x, y, k in [(2, 9, 5), (9, 2, 5), (1, 8, 0)]:
        print(f"withChosen={with_chosen(x, y, k)}")
    for n, x, k in [(0, 5, 2), (3, 5, 2)]:
        print(f"iterated={iterated(n, x, k)}")
    for n, x in [(3, 5), (1, 0)]:
        print(f"iteratedDef={iterated_def(n, x)}")


if __name__ == "__main__":
    main()
