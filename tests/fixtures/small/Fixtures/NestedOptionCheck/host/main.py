from genpy import rt
from genpy.tests.fixtures.small.fixtures.nested_option import code, keep, wrap


def show(x: rt.Some[int | None] | None) -> str:
    if x is None:
        return "none"
    return "some none" if x.val is None else f"some (some {x.val})"


def show_list(x: rt.Some[tuple[str, ...] | None] | None) -> str:
    if x is None:
        return "none"
    return "some none" if x.val is None else f"some (some [{','.join(x.val)}])"


def main() -> None:
    # none, some none, some (some 5): three different values, none of them collapsed
    inputs: list[rt.Some[int | None] | None] = [None, rt.Some(None), rt.Some(5)]
    for x in inputs:
        print(f"{code(keep(x))} {show(keep(x))}")
    for k in (0, 1, 2):
        print(show_list(wrap(("a", "b"), k)))


if __name__ == "__main__":
    main()
