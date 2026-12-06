"""What checking host values costs (docs/costs.md, "Host values"): the time
per call of exported functions and constructors that host code calls, on a
generated tree (a directory holding `gen/`, like tests/py), so that the
trees of two revisions can be compared:

    python3 audit/py/host_checks_bench.py tests/py > after.tsv
    python3 audit/py/host_checks_bench.py <main's tree>/tests/py > before.tsv
    paste before.tsv after.tsv

Prints `case<TAB>n<TAB>nanoseconds per call` (the best of 5 runs of at least
0.1 s each)."""

import sys
import time
from collections.abc import Callable


def per_call(f: Callable[[], object]) -> float:
    best = float("inf")
    for _ in range(5):
        k = 0
        start = time.perf_counter()
        now = start
        while now - start < 0.1:
            for _ in range(10):
                f()
            k += 10
            now = time.perf_counter()
        best = min(best, (now - start) / k)
    return best * 1e9


def main() -> None:
    sys.path.insert(0, sys.argv[1])
    from gen.examples import paxos, semver  # type: ignore[import-not-found]
    from gen.fixtures import collections, deep, printing  # type: ignore[import-not-found]

    cases: list[tuple[str, int, Callable[[], object]]] = []
    for n in (10, 1000, 100_000):
        xs = tuple(range(n))
        # an O(1) function of a list: the check is all the O(n)
        cases.append(("head_or(xs)", n, lambda xs=xs: printing.head_or(xs, True)))
        # an O(n) function of a list
        cases.append(("sum_list(xs)", n, lambda xs=xs: deep.sum_list(xs)))
        m = collections.of_pairs(tuple((i, i) for i in range(n)))
        cases.append(("lookup(leanto map, k)", n, lambda m=m: collections.lookup(m, 1)))
        d = {i: i for i in range(n)}
        cases.append(("lookup(host dict, k)", n, lambda d=d: collections.lookup(d, 1)))
    v = semver.version_parse("1.2.3-beta.1+build.5")
    assert v is not None
    w = semver.version_parse("1.2.4")
    assert w is not None
    cases.append(("version_compare(a, b)", 1, lambda: semver.version_compare(v, w)))
    cases.append(("Version(...) by host", 1, lambda: semver.Version(major=1, minor=2, patch=3, pre=(), build=("a",))))
    node = paxos.node_init(0, (0, 1, 2))
    ev = paxos.Propose(v="x")
    cases.append(("paxos step(n, e)", 1, lambda: paxos.step(node, ev)))
    for name, n, f in cases:
        print(f"{name}\t{n}\t{per_call(f):.0f}", flush=True)


if __name__ == "__main__":
    main()
