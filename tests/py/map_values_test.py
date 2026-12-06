"""Arrays held in HashMap values (Fixtures/MapValues.lean): host code steps
a map of rooms one event at a time and keeps what each call hands out (a
room's old log, the old map); every value must stay as Lean says while
later calls run (tests/vectors/MapValues.lean)."""

import json
from collections.abc import Mapping
from pathlib import Path
from typing import Any

from gen.fixtures import map_values as mv


def dump_j(d: tuple[tuple[int, tuple[int, ...]], ...]) -> list[list[Any]]:
    return [[str(k), [str(x) for x in xs]] for k, xs in d]


def test_rooms_in_a_map_stepped_from_host_code_are_leans() -> None:
    cases: list[dict[str, Any]] = json.loads((Path(__file__).parent / "../vectors/mapvalues.json").read_text(encoding="utf-8"))
    for c in cases:
        at = c["events"]
        evs = tuple(mv.mk_ev(*(int(x) for x in e)) for e in c["events"])
        s = mv.init()
        for e in evs:
            s = mv.step(s, e)
        assert dump_j(mv.dump(s)) == c["rooms"], at
        assert str(s.n) == c["n"], at
        assert dump_j(mv.dump(mv.run(mv.init(), evs))) == c["rooms"], at
        p, q = mv.init(), mv.init()
        peeks: list[tuple[int, ...]] = []
        keeps: list[Mapping[int, mv.Room]] = []
        for e in c["events"]:
            if e[0] != "0":
                continue
            p, log = mv.book_peek(p, int(e[1]), int(e[3]))
            peeks.append(log)
            q, m = mv.book_keep(q, int(e[1]), int(e[3]))
            keeps.append(m)
        assert dump_j(mv.dump(p)) == c["peek"], at
        assert [[str(x) for x in log] for log in peeks] == c["peeks"], at
        assert dump_j(mv.dump(q)) == c["keep"], at
        assert [dump_j(mv.dump_map(m)) for m in keeps] == c["keeps"], at
