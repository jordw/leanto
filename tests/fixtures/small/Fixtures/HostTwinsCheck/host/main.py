from genpy.tests.fixtures.small.fixtures.host_twins import (
    StepAwait,
    StepDone,
    Step,
    Trail,
    advance,
    begin,
    encode_step,
    encode_trail_of_list_nat,
    encode_trail_of_nat,
    extend,
    finish,
    rows_of,
    start_trail,
    trail_rows,
    trail_sum,
)


def ns(xs: tuple[int, ...] | tuple[str, ...]) -> str:
    return ",".join(str(x) for x in xs)


def render_trail(t: Trail[int]) -> str:
    return f"{t.label}|{ns(t.seen)}|{'-' if t.best is None else t.best}"


def render_rows(t: Trail[tuple[int, ...]]) -> str:
    return f"{t.label}|{';'.join(ns(r) for r in t.seen)}"


def render_step(s: Step[tuple[str, ...], int, tuple[int, ...]]) -> str:
    if isinstance(s, StepAwait):
        return f"await [{ns(s.state)}] {s.request}"
    return f"done [{ns(s.result)}]"


def main() -> None:
    t = extend(start_trail("x", (1, 2, 3)), 10)
    print(trail_sum(t))
    print(render_trail(t))
    print(trail_sum(Trail("h", (7, 8), None)))
    print(trail_rows(rows_of((4, 5))))
    print(render_rows(rows_of((4, 5))))
    print(trail_rows(Trail("ab", ((1,), (2, 3)), None)))
    b = begin(("p", "q"))
    print(render_step(b))
    print(render_step(advance(b, 9)))
    print(ns(finish(advance(b, 9))))
    done: Step[tuple[str, ...], int, tuple[int, ...]] = StepDone((5,))
    print(render_step(advance(done, 3)))
    print(render_step(begin(())))
    print(ns(finish(StepDone((1, 2)))))
    print(encode_trail_of_nat(t))
    print(encode_step(advance(b, 9)))
    print(encode_trail_of_list_nat(rows_of((4, 5))))


if __name__ == "__main__":
    main()
