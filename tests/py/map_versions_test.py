"""Map versions (PMap) that host code keeps while it goes on updating the map
(v0.4 plan item 13; TS audit #5). An update leaves the old version a note to
undo it, and the line is cut every 2n + 16 notes, so a kept version costs
O(n), not O(later updates) (memory: tests/perf/versions). Every kept version
must still read its own entries: tests/vectors/mapversions.json, computed by
Lean (tests/vectors/MapVersions.lean)."""

import json
from collections.abc import Mapping
from pathlib import Path
from typing import Any

from gen import leanto_rt as rt

V: Any = json.loads((Path(__file__).parent / "../vectors/mapversions.json").read_text(encoding="utf-8"))


def entries(m: Mapping[int, int]) -> list[list[str]]:
    return [[str(k), str(v)] for k, v in sorted(m.items())]


def versions() -> list[Mapping[int, int]]:
    m: Mapping[int, int] = {}
    out: list[Mapping[int, int]] = []
    for k, v in V["ops"]:
        m = rt.map_erase(m, int(k)) if v is None else rt.map_insert(m, int(k), int(v))
        out.append(m)
    return out


def test_every_kept_version_reads_its_entries() -> None:
    vs = versions()
    want = V["versions"]
    # newest first, then oldest first: both orders rebuild through notes
    half = len(vs) // 2
    for i in range(len(vs) - 1, half - 1, -1):
        assert entries(vs[i]) == want[i], i
    for i in range(half):
        assert entries(vs[i]) == want[i], i


def test_an_old_version_updates_after_the_newest_moved_on() -> None:
    vs = versions()
    for b in V["branches"]:
        i = int(b["i"])
        assert entries(rt.map_insert(vs[i], 99, i)) == b["entries"], i


def bump(m: Mapping[int, int], k: int) -> Mapping[int, int]:
    return rt.map_insert(m, k, rt.map_get_d(m, k, 0) + 1)


def test_a_kept_version_after_many_updates() -> None:
    kept: Mapping[int, int] = {}
    for k in range(10):
        kept = bump(kept, k)
    m = kept
    for i in range(int(V["bump"]["bumps"])):
        m = bump(m, i % 10)
    assert entries(m) == V["bump"]["final"]
    assert entries(kept) == V["bump"]["kept"]
