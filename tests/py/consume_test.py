"""Consuming entry points (`step_consume`, Leanto/Own.lean "The boundary
with host code"): host code drives a state machine one event at a time,
`s = step_consume(s, e)`, and the state's arrays are updated in place (lists
the host then holds as `Held`, which compare, hash and concatenate as the
tuples they stand for). Every final state must be Lean's
(tests/vectors/HostStep.lean and HostStepDup.lean), every array a call
hands out must stay as Lean says while later consuming calls run, and a
plain call must leave its argument as it was."""

import json
from pathlib import Path
from typing import Any

from gen.fixtures import host_step as hs
from gen.fixtures import host_step_dup as hd


def vectors(name: str) -> list[dict[str, Any]]:
    return json.loads((Path(__file__).parent / f"../vectors/{name}.json").read_text(encoding="utf-8"))


def init() -> hs.Log:
    return hs.Log(log=(), count=0)


def nats(xs: tuple[int, ...]) -> list[str]:
    return [str(x) for x in xs]


def log_j(s: hs.Log) -> dict[str, Any]:
    return {"log": nats(s.log), "count": str(s.count)}


def two_j(t: hd.Two) -> dict[str, Any]:
    return {"a": nats(t.a), "b": nats(t.b)}


def test_consuming_entry_points_give_leans_states() -> None:
    for c in vectors("hoststep"):
        s, t, r = init(), init(), init()
        xs: tuple[int, ...] = ()
        o = hs.Outer(inner=init(), name="o", seen=())
        outs: list[int] = []
        for e in map(int, c["events"]):
            s = hs.step_consume(s, e)
            t, x = hs.step_out_consume(t, e)
            outs.append(x)
            r = hs.step_reset_consume(r, e)
            xs = hs.push_event_consume(xs, e)
            o = hs.step_outer_consume(o, e)
        at = c["events"]
        assert log_j(s) == c["step"], at
        assert log_j(t) == c["stepOut"], at
        assert [str(x) for x in outs] == c["outs"], at
        assert log_j(r) == c["stepReset"], at
        assert nats(xs) == c["pushEvent"], at
        assert {"inner": log_j(o.inner), "name": o.name, "seen": nats(o.seen)} == c["stepOuter"], at
        assert str(hs.total(s)) == c["total"], at
        # what the host holds is usable as the tuples it stands for: in
        # comparisons, hashes, plain functions and a new state
        plain = init()
        for e in map(int, c["events"]):
            plain = hs.step(plain, e)
        assert s == plain and s.log == plain.log and hash(s.log) == hash(plain.log), at
        assert hs.step(s, 7) == hs.step(plain, 7), at
        assert hs.step_consume(hs.Log(log=s.log + (7,), count=s.count), 0).log == plain.log + (7,), at


def test_plain_functions_leave_their_arguments_as_they_were() -> None:
    for c in vectors("hoststep"):
        s = init()
        kept: list[tuple[hs.Log, dict[str, Any]]] = []
        for e in map(int, c["events"]):
            kept.append((s, log_j(s)))
            s = hs.step(s, e)
        assert log_j(s) == c["step"]
        for v, j in kept:
            assert log_j(v) == j


def test_a_constant_array_put_in_a_state_is_copied() -> None:
    lean = next(c for c in vectors("hoststep") if c["events"] == ["0"])["stepReset"]
    r = hs.step_reset_consume(init(), 0)
    for e in (1, 2, 3):
        r = hs.step_reset_consume(r, e)
    assert log_j(hs.step_reset(init(), 0)) == lean
    assert log_j(hs.step_reset_consume(init(), 0)) == lean


def test_only_functions_that_update_in_place_get_one() -> None:
    assert callable(hs.step_consume)
    assert not hasattr(hs, "total_consume")
    # these update an array the result holds too: nothing to consume
    assert not hasattr(hd, "step_keep_consume") and not hasattr(hd, "shift_consume")


def test_arrays_a_consuming_call_hands_out_are_the_hosts_own() -> None:
    for c in vectors("hoststepdup"):
        d, k, p, cs = init(), init(), init(), init()
        # the host's own `t`, which `carry_consume` does not consume
        held = hs.Log(log=(1, 2), count=2)
        tw = hd.Two(a=(), b=())
        sh = hd.Two(a=(), b=())
        dups: list[tuple[int, ...]] = []
        keeps: list[tuple[int, ...]] = []
        pairs: list[hs.Log] = []
        for e in map(int, c["events"]):
            d, x = hd.step_dup_consume(d, e)
            dups.append(x)
            k, y = hd.step_keep(k, e)
            keeps.append(y)
            p, q = hd.pair_consume(p, e)
            pairs.append(q)
            tw = hd.twin_consume(tw, e)
            sh = hd.shift(sh, e)
            # what a consuming function returns may be consumed in turn
            cs, h = hd.carry_consume(cs, held, e)
            assert log_j(hs.step_reset_consume(h, 9)) == c["carried"]
        at = c["events"]
        assert log_j(d) == c["stepDup"], at
        assert [nats(x) for x in dups] == c["dups"], at
        assert log_j(k) == c["stepKeep"], at
        assert [nats(x) for x in keeps] == c["keeps"], at
        assert log_j(p) == c["pair"], at
        assert [log_j(x) for x in pairs] == c["pairs"], at
        assert two_j(tw) == c["twin"], at
        assert two_j(sh) == c["shift"], at
        assert log_j(held) == c["held"], at
        assert log_j(cs) == c["carry"], at
