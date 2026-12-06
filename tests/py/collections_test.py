"""Std.HashMap and Array library functions (Fixtures/Collections.lean): the
maps as host code sees them. Their results are checked in every language by
Fixtures/Replay/Collections.lean (replay_test.py)."""

from gen.fixtures import collections as C


def test_host_lookups_compare_keys_by_value_and_updates_never_modify_their_argument() -> None:
    assert C.tally(("x",)).get("x") == 1
    assert C.of_pairs(((5, 1),)).get(int("5")) == 1
    m = C.of_pairs(((1, 1), (2, 2), (3, 3), (4, 4), (5, 5)))
    C.edit(m)
    assert len(m) == 5
    assert m.get(1) == 1


def test_pmap_reads_without_the_lock_stay_on_their_version() -> None:
    # audit/py F13: reads of the newest version skip the lock; an update of
    # that same version by another thread must never show through. Keys are
    # dataclasses, whose __hash__/__eq__ run Python code: the threads can
    # switch in the middle of a read.
    import sys
    import threading
    from dataclasses import dataclass

    from gen import leanto_rt as rt

    @dataclass(frozen=True)
    class K:
        i: int

    keys = [K(i) for i in range(64)]
    base: rt.PMap[K, int] = rt.PMap({k: 0 for k in keys})
    new = K(-1)
    wrong: list[str] = []
    stop = False

    def update() -> None:
        while not stop:
            base.updated(sets=[(keys[i], 1) for i in range(0, 64, 3)] + [(new, 1)], dels=[keys[5], keys[7]])

    def read() -> None:
        for _ in range(20_000):
            for k in (keys[0], keys[3], keys[5], keys[7], keys[63]):
                if base.get(k) != 0:
                    wrong.append(f"get({k}) = {base.get(k)}")
                if k not in base:
                    wrong.append(f"{k} not in base")
            if new in base or base.get(new) is not None:
                wrong.append("new key in base")
            if len(base) != 64:
                wrong.append(f"len {len(base)}")

    old = sys.getswitchinterval()
    sys.setswitchinterval(1e-6)
    try:
        ws = [threading.Thread(target=update) for _ in range(2)]
        rs = [threading.Thread(target=read) for _ in range(3)]
        for t in ws + rs:
            t.start()
        for t in rs:
            t.join()
        stop = True
        for t in ws:
            t.join()
    finally:
        sys.setswitchinterval(old)
    assert wrong == []
