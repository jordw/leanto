"""The scaling benchmarks (Fixtures/Perf.lean) timed in Python for
`bin/test --perf` (port of tests/ts/perf.ts): prints
`bench<TAB>n<TAB>seconds per call` for every size in tests/perf/benches.tsv.
Not a test file (pytest collects *_test.py only)."""

import sys
import time
from pathlib import Path

from gen.fixtures import cases as C
from gen.fixtures import host_step as HS


def host_step(n: int) -> int:
    """`perf.hostStep`: a state machine fed one event per call through its
    consuming entry point (Lean's `perf.hostStep` is the same loop inside
    Lean)."""
    s = HS.Log(log=(), count=0)
    for i in range(1, n + 1):
        s = HS.step_consume(s, i)
    return len(s.log) + s.count


# benchmarks host code drives itself
HOST = {"hostStep": host_step}


def sample(w: str, n: int) -> float:
    """Seconds per call: calls repeated for at least 20 ms."""
    start = time.perf_counter()
    k = 0
    now = start
    sink = 0
    host = HOST.get(w)
    while k == 0 or now - start < 0.02:
        sink += host(n) if host is not None else len(C.run(f"perf.{w}", str(n)))
        k += 1
        now = time.perf_counter()
    if sink == 0:
        print(f"{w}: empty result", file=sys.stderr)
    return (now - start) / k


def median3(w: str, n: int) -> float:
    return sorted([sample(w, n), sample(w, n), sample(w, n)])[1]


def main() -> None:
    sys.setrecursionlimit(100_000)
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent / "../perf/benches.tsv"
    for line in path.read_text().splitlines():
        if line.startswith("#") or not line.strip():
            continue
        w, sizes = line.split("\t")
        ns = [int(s) for s in sizes.split()]
        # warm up for 0.3 s at the smallest size
        t0 = time.perf_counter()
        while time.perf_counter() - t0 < 0.3:
            sample(w, ns[0])
        for n in ns:
            t = median3(w, n)
            print(f"{w}\t{n}\t{t}", flush=True)
            if t > 2:
                break


if __name__ == "__main__":
    main()
