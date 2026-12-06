"""The memory case of `bin/test --perf` (tests/perf/versions.py): a host keeps
version 0 of a 10-key map and applies 400,000 updates to the newest. Prints
`updates<TAB>bytes live` (tracemalloc) after 0, 100,000 and 400,000 updates,
with version 0 and the newest alive. Not a test file (pytest collects
*_test.py only)."""

import gc
import tracemalloc
from collections.abc import Mapping

from gen import leanto_rt as rt


def bump(m: Mapping[int, int], k: int) -> Mapping[int, int]:
    return rt.map_insert(m, k, rt.map_get_d(m, k, 0) + 1)


def main() -> None:
    tracemalloc.start()
    kept: Mapping[int, int] = {}
    for k in range(10):
        kept = bump(kept, k)
    m = kept
    done = 0
    for n in (0, 100_000, 400_000):
        for i in range(done, n):
            m = bump(m, i % 10)
        done = n
        gc.collect()
        print(f"{n}\t{tracemalloc.get_traced_memory()[0]}", flush=True)
    assert dict(kept) == {k: 1 for k in range(10)}, "kept version changed"
    assert m[3] == 40_001, "newest version wrong"


main()
