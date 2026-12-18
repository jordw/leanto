"""The generated Python against Lean's own answers (Small/Vectors.lean, Small/SampleVectors.lean).

Values are converted to and from Lean's JSON by the types that the generated code declares.
"""

import json
import re
import sys
from collections.abc import Callable
from functools import cache, reduce
from pathlib import Path
from typing import Any, Literal, TypeAliasType, get_args, get_origin, get_type_hints

root = Path(__file__).parents[2] / ".lake/py-new"
sys.path.insert(0, str(root))
from gen import cart, consent, flags, money, ops, orset, paxos, raft, rt, semver, validators  # type: ignore  # noqa: E402

hints = cache(get_type_hints)


def camel(s: str) -> str:
    return re.sub(r"_([a-z0-9])", lambda m: m[1].upper(), s.removesuffix("_"))


def snake(s: str) -> str:
    return re.sub(r"(?<=[a-z0-9])([A-Z])", lambda m: "_" + m[1].lower(), s)


def put(t: Any, env: dict[Any, Any]) -> Any:
    """`t` with its type parameters given."""
    if not env:
        return t
    return env[t] if t in env else t[tuple(env.get(a, a) for a in get_args(t))] if get_args(t) and get_origin(t) not in (None, tuple) else t


def out(v: Any, t: Any) -> Any:
    """What Lean's JSON has for `v`, a value of type `t`: numbers as strings, lists as arrays."""
    o, a = get_origin(t), get_args(t)
    if o is rt.List:
        return [out(x, a[0]) for x in rt.array(v)]
    if o is rt.Map:
        return out(ops.stock_list(v), rt.List[tuple[a[0], a[1]]])
    if isinstance(o or t, TypeAliasType):
        alias = o or t
        if get_origin(alias.__value__) is Literal:
            assert v in get_args(alias.__value__)
            return v
        tag = type(v).__name__.removeprefix(alias.__name__)
        cls = next(c for c in get_args(alias.__value__) if (get_origin(c) or c) is type(v))
        if o:
            cls = type(v)[tuple(dict(zip(alias.__type_params__, a, strict=True))[x] for x in get_args(cls))]
        return {"tag": tag[0].lower() + tag[1:], **out(v, cls)}
    if o is tuple:
        assert type(v) is tuple
        return [out(x, a[0]) for x in v] if a[-1] is ... else [out(x, y) for x, y in zip(v, a, strict=True)]
    if type(None) in a:
        return None if v is None else out(v, next(x for x in a if x is not type(None)))
    assert type(v) is (o or t), (v, t)
    if t is int:
        return str(v)
    env = dict(zip(o.__type_params__, a, strict=True)) if o else {}
    return v if t in (str, bool) else {camel(f): out(getattr(v, f), put(h, env)) for f, h in hints(o or t).items()}


def into(v: Any, t: Any) -> Any:
    """The value of type `t` that `v` is in Lean's JSON."""
    o, a = get_origin(t), get_args(t)
    if o is rt.List:
        return rt.list_of(into(x, a[0]) for x in v)
    if o is rt.Map:
        return reduce(lambda m, kv: ops.stock(m, kv[0], int(kv[1])), v, ops.no_stock())
    if isinstance(t, TypeAliasType):
        if get_origin(t.__value__) is Literal:
            return v
        cls = next(c for c in get_args(t.__value__) if c.__name__.lower() == (t.__name__ + v["tag"]).lower())
        return into(v, cls)
    if o is tuple:
        return tuple(into(x, a[0]) for x in v)
    if t in (int, str, bool):
        return t(v)
    return t(*(into(v[camel(f)] if camel(f) in v else "", h) for f, h in hints(t).items()))


def call(f: Callable[..., Any], args: list[Any]) -> Any:
    h = dict(hints(f))
    r = h.pop("return")
    return out(f(*(into(v, t) for v, t in zip(args, h.values(), strict=True))), r)


bad = 0


def check(what: str, got: Any, want: Any) -> None:
    global bad
    if got != want:
        bad += 1
        if bad <= 5:
            print(f"DIFF {what}\n got {got!r}\nLean {want!r}")


def churn(k: str) -> Any:
    m = ops.no_stock()
    for i in range(200):
        m = ops.stock(m, str(i * int(k) % 211), i + 1)
    for i in range(100):
        m = ops.remove(m, str(i * int(k) % 211))
    return out(m, hints(ops.no_stock)["return"])


# Lean's answer is a pair of pairs written flat, or the same shape as ours
rows = json.loads((root / "ops.json").read_text())
for f, args, want in rows:
    got = churn(*args) if f == "churn" else call(getattr(cart if f in ("subtotal", "tierPct") else ops, snake(f)), args)
    check(f"{f} {args}", got, want)
print(f"{len(rows) - bad} of {len(rows)} agree with Lean, {len({r[0] for r in rows})} functions")

# Lists fixture against Lean's answers (boundary wrappers are trusted code).
assert ops.total_bag(ops.Bag(items=(1, 2, 3), label="x")) == 6
assert ops.total_bag(ops.Bag(items=(), label="")) == 0
_bag = ops.bag_of((4, 5), "y")
assert _bag.label == "y" and tuple(_bag.items) == (4, 5)
assert ops.shifted(((10, (1, 2)), (100, (3,)))) == (11, 12, 103)
assert ops.shifted(()) == ()
assert ops.sum_opt((1, 2)) == 3 and ops.sum_opt(None) == 0
assert ops.cmd_size(ops.CmdLogin(sessions=("a", "b"))) == 2
assert ops.cmd_size(ops.CmdLogin(sessions=None)) == 0
assert ops.cmd_size(ops.CmdPing()) == 1
assert ops.cmd_size(ops.CmdStore(inner=ops.Inner(tags=("x", "y"), n=2))) == 4
assert type(ops.cmd_of(0)) is ops.CmdPing
_c5 = ops.cmd_of(5)
assert type(_c5) is ops.CmdLogin and tuple(_c5.sessions) == ("a", "b")
_in = ops.inner_of(("t",), 3)
assert tuple(_in.tags) == ("t",) and _in.n == 3
_wc = ops.wrap_cmd(ops.Inner(tags=("x",), n=2))
assert type(_wc) is ops.CmdStore and tuple(_wc.inner.tags) == ("x",) and _wc.inner.n == 2
assert ops.cmd_total(ops.CmdPing()) == 4


def v(s: str) -> Any:
    return semver.version_parse(s)


def run_paxos(*a: str) -> Any:
    size, drop, timeout, seed, steps = map(int, a)
    c = paxos.simulate(paxos.Config(size, drop, timeout), seed, steps)
    inflight = len(rt.array(c.inflight))
    return [list(rt.array(paxos.cluster_chosen(c))), paxos.cluster_agrees(c), str(c.steps), str(c.delivered), str(c.dropped), str(inflight), str(c.seed)]


def op(k: Any, a: Any, b: Any, e: str) -> Any:
    if int(k) == 0:
        return orset.OpAdd(int(a), e)
    return orset.OpRemove(int(a), e) if int(k) == 1 else orset.OpMerge(int(a), int(b))


def run_orset(n: str, ops_: Any) -> Any:
    def size(t: Any) -> str:
        return str(t.size if t is not None else 0)

    rs = orset.run(int(n), rt.list_of(op(*o) for o in ops_))
    return [
        [list(rt.array(orset.elements(orset.state_elements(r.state)))), size(r.state.adds.tree), size(r.state.removed.tree), orset.state_contains(r.state, "e3")]
        for r in rs
    ]


def run_raft(*a: str) -> Any:
    size, drop, seed, steps = map(int, a)
    c = raft.simulate(raft.Config(size, 4, 12, 6, 2, 2, drop, 5), seed, steps)
    r = [out(raft.cluster_leaders(c), hints(raft.cluster_leaders)["return"]), [[str(e.term), e.cmd] for e in c.committed],
         [[str(n.current_term), str(len(n.log)), str(n.commit_index)] for n in c.nodes]]  # fmt: skip
    r += [f(c) for f in (raft.cluster_election_safety, raft.cluster_log_matching, raft.cluster_state_machine_safety, raft.cluster_leader_completeness)]
    return r + [str(x) for x in (c.delivered, c.dropped, c.duplicated, c.crashes, c.partitions, c.requests, c.seed)]


special: dict[str, Callable[..., Any]] = {
    "roundTrip": lambda s: None if v(s) is None else semver.version_to_string(v(s)),
    "compare": lambda a, b: out(semver.version_compare(v(a), v(b)), hints(semver.version_compare)["return"]),
    "satisfies": lambda r, a: semver.satisfies(r, v(a)),
    "paxos": run_paxos,
    "orset": run_orset,
    "raft": run_raft,
}
before = bad
n = 0
data = json.loads((root / "samples.json").read_text())
for f, args, want in data["rows"]:
    n += 1
    if f in special:
        got = special[f](*args)
    else:
        got = call(next(getattr(m, snake(f)) for m in (money, validators, flags) if hasattr(m, snake(f))), args)
    check(f"{f} {args}", got, want)
asked: dict[str, None] = {}
for run in data["runs"]:
    s = consent.start(into(run["request"], consent.ConsentRequest))
    for i, want in enumerate(run["steps"]):
        n += 1
        check("consent", out(s, hints(consent.start)["return"]), want)
        asked[want.get("request", {}).get("tag", "done")] = None
        if isinstance(s, consent.StepDone) or i == len(run["responses"]):
            break
        s = consent.resume(s.state, into(run["responses"][i], consent.Response))
print(f"{n - bad + before} of {n} sample answers agree with Lean; consent asked for: {', '.join(asked)}")

# What is not a value of the argument's type is refused, and says where.
cfg = paxos.Config(3, 0, 0)
refused: list[tuple[str, Callable[[], object]]] = [
    ("tier_pct: a", lambda: cart.tier_pct("platinum")), ("format: cents", lambda: money.format(1.5)), ("format: cents", lambda: money.format(True)),
    ("parse: s", lambda: money.parse(None)), ("parse: s", lambda: money.parse("\ud800")), ("parse: s", lambda: money.parse(b"a")),
    ("simulate: seed", lambda: paxos.simulate(cfg, 2**64, 1)), ("simulate: steps", lambda: paxos.simulate(cfg, 1, -1)),
    ("simulate: cfg", lambda: paxos.simulate(None, 1, 1)), ("Config.size", lambda: paxos.Config("3", 0, 0)), ("Ballot.node", lambda: paxos.Ballot(1, -1)),
    ("ledger_balance: charges", lambda: money.ledger_balance([1, 2])), ("ledger_balance: charges", lambda: money.ledger_balance((1, ("2", None)))),
    ("arrs: xs", lambda: ops.arrs((1, -2), 0, 0)), ("arrs: xs", lambda: ops.arrs([1, 2], 0, 0)), ("arrs: xs", lambda: ops.arrs((1, True), 0, 0)),
]  # fmt: skip
for place, g in refused:
    try:
        g()
    except (TypeError, ValueError) as e:
        if str(e).startswith(place + ": expected"):
            continue
        print(f"refused for another reason: {place}: {e}")
    else:
        print(f"not refused: {place}")
    bad += 1
print(f"{len(refused)} wrong arguments tried")
assert rt.nat_repr(10**20000 + 7) == "1" + "0" * 19999 + "7"
sys.exit(bad > 0)
