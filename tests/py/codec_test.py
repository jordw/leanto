"""JSON codecs (docs/design.md §3.5) against Lean's own encoding; port of
tests/ts/codec.test.ts. Every case of tests/vectors/codecs.json (from
tests/vectors/Codecs.lean, written by `Leanto.EncodeJson`) is computed again
here from its kind and args: the generated codec must decode Lean's JSON to
that value and encode the value to Lean's JSON text exactly. Then round trips
over random values, and decoders' errors on malformed input (the TypeScript
decoders' messages, word for word)."""

import json
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import pytest

from gen import leanto_rt as rt
from gen.examples import cart as C
from gen.examples import or_set as O
from gen.examples import paxos as P
from gen.examples import raft as R
from gen.examples import semver as S
from gen.fixtures import bounded as B
from gen.fixtures import classes as K
from gen.fixtures import lib as L
from gen.fixtures import generic_option as GO
from gen.fixtures import json_names as JN
from gen.fixtures import nested_option as N
from gen.fixtures import regress as G
from gen.fixtures import semantics as M
from gen.fixtures import spike as X
from gen.fixtures import trees as T
from gen import lean as Ord

VECTORS: list[dict[str, Any]] = json.loads((Path(__file__).parent / "../vectors/codecs.json").read_text())


@dataclass(frozen=True)
class Case[T]:
    """A codec and a value of its type."""

    codec: rt.Codec[T]
    value: T


def c[T](codec: rt.Codec[T], value: T) -> Case[Any]:
    return Case(codec, value)


PAXOS_CFGS = (P.Config(3, 0, 2), P.Config(5, 10, 5), P.Config(7, 30, 10))
RAFT_CFGS = (R.Config(3, 3, 10, 8, 0, 0, 0, 0), R.Config(5, 3, 8, 5, 1, 1, 10, 5))
ORSET_OPS: tuple[O.Op, ...] = (
    O.OpAdd(0, "a"), O.OpAdd(1, "b"), O.OpAdd(0, "𝄞"), O.OpRemove(0, "a"), O.OpMerge(1, 0), O.OpAdd(2, "é"),
    O.OpMerge(2, 1), O.OpRemove(2, "b"), O.OpAdd(1, "a"), O.OpMerge(0, 2))
WIDE = G.Wide(1, 2, 3)
PAXOS_STEP = rt.prod_codec(P.node_codec, rt.list_codec(P.packet_codec))
RAFT_STEP = rt.prod_codec(R.node_codec, rt.list_codec(R.packet_codec))
U8, U16, U32, U64 = rt.uint_codec(8), rt.uint_codec(16), rt.uint_codec(32), rt.uint_codec(64)

KINDS: dict[str, Callable[[list[str]], Case[Any]] | None] = {
    "paxos.simulate": lambda a: c(P.cluster_codec, P.simulate(PAXOS_CFGS[int(a[0])], int(a[1]), int(a[2]))),
    "raft.simulate": lambda a: c(R.cluster_codec, R.simulate(RAFT_CFGS[int(a[0])], int(a[1]), int(a[2]))),
    "paxos.step.propose": lambda _: c(PAXOS_STEP, P.step(P.node_init(1, (0, 2)), P.EventPropose('v"1"'))),
    "paxos.step.timeout": lambda _: c(PAXOS_STEP, P.step(P.node_init(1, (0, 2)), P.EventTimeout())),
    "raft.step.timeout": lambda _: c(RAFT_STEP, R.step(R.node_init(1, (0, 2)), R.EventElectionTimeout())),
    "raft.step.request": lambda _: c(RAFT_STEP, R.step(R.node_init(1, (0, 2)), R.EventClientRequest("set x"))),
    "orset.run": lambda a: c(rt.list_codec(O.replica_codec), O.run(3, ORSET_OPS[: int(a[0])])),
    "semver.parse": lambda a: c(rt.option_codec(S.version_codec), S.version_parse(a[0])),
    "cart.items": lambda _: c(rt.list_codec(C.line_item_codec), (C.LineItem("a-1", 250, 3), C.LineItem("", 0, 2**64))),
    "cart.tiers": lambda _: c(rt.list_codec(C.tier_codec), ("basic", "silver", "gold")),
    "spike.pair": lambda _: c(X.pair_codec(rt.string_codec), X.swap(X.Pair("x", "y"))),
    "spike.pairNat": lambda _: c(X.pair_codec(rt.nat_codec), X.swap(X.Pair(1, 2))),
    "spike.shapes": lambda _: c(rt.list_codec(X.shape_codec), (X.ShapeCircle(2), X.ShapeRect(3, 4), X.ShapeEmpty())),
    "spike.posnat": lambda _: c(X.pos_nat_codec, X.pos_nat_one()),
    "regress.odd": lambda _: c(rt.list_codec(G.odd_codec), G.odd_sample()),
    "regress.labeled": lambda _: c(rt.list_codec(G.labeled_codec), (G.mk_item("t"), G.LabeledBlank())),
    "regress.wide": lambda _: c(rt.prod_codec(G.narrow_codec, G.wide_codec), (G.narrow(G.bump_a(WIDE)), G.bump_a(WIDE))),
    "regress.pt": lambda _: c(rt.list_codec(G.pt_codec), (G.Pt(0, -5), G.Pt(7, 123456789012345678901234567890))),
    "regress.widths": lambda _: c(rt.prod_codec(U8, U64), G.widths(4294967295)),
    "regress.meters": lambda a: c(rt.list_codec(G.meter_codec), G.meters(int(a[0]))),
    "semantics.pt": lambda _: c(M.pt_codec, M.Pt(-1, 1)),
    "semantics.enums": lambda _: c(rt.prod_codec(M.suit_codec, rt.list_codec(M.color_codec)), ("spades", ("red", "blue"))),
    "lib.split": lambda _: c(rt.prod_codec(rt.list_codec(L.order_codec), rt.list_codec(L.order_codec)),
                             L.split((L.Order("o1", 5, True), L.Order("o\n2", 0, False)))),
    "classes.money": lambda _: c(rt.list_codec(K.money_codec), (K.Money(0), K.Money(12345))),
    "classes.order": lambda _: c(rt.list_codec(Ord.ordering_codec), (K.order(1, 2), K.order(2, 2), K.order(3, 2))),
    "builtin.strings": lambda _: c(rt.list_codec(rt.string_codec),
                                   ("", '"quoted" \\ back', "tab\tnl\ncr\rff\fbs\bnul\0us\x1f del\x7f", "é 𝄞 \u2028 \ue000")),
    "builtin.chars": lambda _: c(rt.list_codec(rt.char_codec), ("a", '"', "\0", "é", "𝄞", "\uffff")),
    "builtin.except": lambda _: c(rt.list_codec(rt.except_codec(rt.string_codec, rt.nat_codec)), (rt.Ok(3), rt.Err("bad"))),
    "builtin.optionUnit": lambda _: c(rt.list_codec(rt.boxed_option_codec(rt.unit_codec)), (None, rt.Some(None))),
    "builtin.options": lambda _: c(rt.list_codec(rt.option_codec(rt.nat_codec)), (None, 0)),
    "builtin.nestedOptions": lambda _: c(rt.list_codec(rt.boxed_option_codec(rt.option_codec(rt.nat_codec))),
                                         (None, rt.Some(None), rt.Some(0))),
    "builtin.optionMap": lambda _: c(rt.map_codec(rt.string_codec, rt.option_codec(rt.nat_codec)), {"a": None, "b": 2}),
    "nested.slots": lambda a: c(N.slots_codec, N.mk_slots(N.parse_nested(a[0]), a[1] == "t")),
    "generic.holder": lambda a: c(GO.holder_at_option_t_codec(rt.nat_codec), GO.mk_holder(GO.parse_opts(a[0]))),
    "generic.holderOpts": lambda a: c(GO.holder_at_option_t_codec(rt.nat_codec), GO.holder_of_opts(GO.parse_opts(a[0]))),
    # JSON keys and tags are Lean's names, not the generated identifiers
    "names.rate": lambda a: c(JN.rate_codec, JN.mk_rate(int(a[0]))),
    "names.shapes": lambda a: c(rt.list_codec(JN.shape_codec), JN.mk_shapes(int(a[0]))),
    "names.dir": lambda a: c(JN.dir_codec, JN.mk_dir(int(a[0]))),
    "trees.full": lambda a: c(T.tree_codec, T.tree_full(int(a[0]), int(a[1]), "n")),
    "trees.path": lambda a: c(T.tree_codec, T.tree_path(int(a[0]))),
    "trees.value": lambda a: c(T.value_codec, T.value_sample(int(a[0]))),
    "trees.expr": lambda a: c(T.expr_codec, T.expr_chain(int(a[0]))),
    "builtin.uints": lambda _: c(rt.prod_codec(U8, rt.prod_codec(U16, rt.prod_codec(U32, U64))),
                                 (255, (65535, (4294967295, 18446744073709551615)))),
    "builtin.ints": lambda _: c(rt.list_codec(rt.int_codec), (0, -1, 1, -18446744073709551617)),
    "builtin.bigNats": lambda a: c(rt.list_codec(rt.nat_codec), (7 ** int(a[0]), 10 ** int(a[0]) + 1)),
    "builtin.bigInts": lambda a: c(rt.list_codec(rt.int_codec), (-(7 ** int(a[0])), -(10 ** int(a[0])) - 1)),
    "builtin.map": lambda _: c(rt.map_codec(rt.prod_codec(rt.string_codec, rt.nat_codec), rt.bool_codec),
                               {("b", 2): True, ("a", 10): False, ("a", 9): True}),
    "builtin.set": lambda _: c(rt.set_codec(rt.string_codec), rt.set_of_list(("z", "é", "𝄞", "\ue000", "a"))),
    "builtin.treeMap": lambda _: c(
        rt.tree_map_codec(rt.string_codec, rt.nat_codec),
        rt.tree_map_of((("z", 1), ("", 2), ("é", 3), ("😀", 4), ("a", 5), ("a", 6))),
    ),
    "builtin.treeSet": lambda _: c(rt.tree_set_codec(rt.int_codec), rt.tree_set_of((3, -1, 2, 3))),
    "builtin.unit": lambda _: c(rt.unit_codec, None),
}


def test_codecs_agree_with_leans_encoding_on_every_vector() -> None:
    assert len(VECTORS) == 118
    seen: set[str] = set()
    for v in VECTORS:
        kind: str = v["kind"]
        assert kind in KINDS, f"no Python case for {kind}"
        seen.add(kind)
        mk = KINDS[kind]
        if mk is None:
            continue
        case = mk(v["args"])
        label = f"{kind} {' '.join(v['args'])}"
        assert case.codec.decode(v["json"]) == case.value, f"{label}: decode(Lean's JSON) differs"
        assert case.codec.encode(case.value) == v["json"], f"{label}: encode differs"
        # and back: decode ∘ encode on the value, encode ∘ decode on the text
        assert case.codec.decode(case.codec.encode(case.value)) == case.value, label
        assert case.codec.encode(case.codec.decode(v["json"])) == v["json"], label
    assert seen == set(KINDS), "a Python case has no Lean vector"


def test_option_of_a_nullable_type_is_boxed() -> None:
    """`some none` is `{"some": null}`: `boxed_option_codec`; `option_codec`
    refuses a nullable inner codec, which would make it `none`."""
    boxed = rt.boxed_option_codec(rt.option_codec(rt.nat_codec))
    assert boxed.encode(rt.Some(None)) == '{"some":null}'
    assert boxed.decode('{"some":null}') == rt.Some(None)
    assert boxed.decode("null") is None
    with pytest.raises(rt.DecodeError):
        boxed.decode('{"other":1}')
    with pytest.raises(TypeError):
        rt.option_codec(rt.unit_codec)


class Rand:
    """The TS test's seeded generator."""

    def __init__(self) -> None:
        self.seed = 12345

    def __call__(self, n: int) -> int:
        self.seed = (self.seed * 1103515245 + 12345) % 2147483648
        return self.seed % n


CHARS = ("a", "Z", "0", '"', "\\", "\n", "\0", "é", "𝄞", "\u2028", "\ue000", "\uffff")


def test_random_values_round_trip_and_encode_deterministically() -> None:
    r = Rand()

    def s() -> str:
        return "".join(CHARS[r(len(CHARS))] for _ in range(r(5)))

    def big() -> int:
        return (0, 1, 2**64 - 1, 2**64, 10**30, r(1000))[r(6)]

    def many[T](f: Callable[[], T]) -> tuple[T, ...]:
        return tuple(f() for _ in range(r(4)))

    def ballot() -> P.Ballot:
        return P.Ballot(big(), big())

    def msg() -> P.Msg:
        k = r(4)
        if k == 0:
            return P.MsgPrepare(ballot())
        if k == 1:
            return P.MsgPromise(ballot(), None if r(2) else (ballot(), s()))
        if k == 2:
            return P.MsgNack(ballot(), ballot())
        return P.MsgDecided(s())

    def state() -> O.State:
        tags = many(lambda: (s(), O.Tag(big(), big())))
        return O.State(rt.set_of_list(tags), rt.set_of_list(tags[:1]))

    cases: list[Callable[[], Case[Any]]] = [
        lambda: c(rt.list_codec(P.packet_codec), many(lambda: P.Packet(big(), big(), msg()))),
        lambda: c(rt.list_codec(C.line_item_codec), many(lambda: C.LineItem(s(), big(), big()))),
        lambda: c(rt.list_codec(G.pt_codec), many(lambda: G.Pt(big(), -big() if r(2) else big()))),
        lambda: c(X.pair_codec(rt.option_codec(rt.char_codec)), X.Pair(None if r(2) else "𝄞", CHARS[r(len(CHARS))])),
        lambda: c(O.state_codec, state()),
        lambda: c(rt.map_codec(rt.string_codec, rt.list_codec(rt.int_codec)), dict(many(lambda: (s(), many(lambda: -big()))))),
        lambda: c(rt.list_codec(B.lease_codec), many(lambda: B.Lease((r(2) * 2 - 1) * r(2**31) * r(2**22), r(2**31) * r(2**22)))),
    ]
    for i in range(2000):
        case = cases[i % len(cases)]()
        text = case.codec.encode(case.value)
        back = case.codec.decode(text)
        assert back == case.value, text
        assert case.codec.encode(back) == text


def test_maps_and_sets_encode_the_same_whatever_their_insertion_order() -> None:
    m = rt.map_codec(rt.string_codec, rt.nat_codec)
    a = {"x": 1, "𝄞": 2, "\ue000": 3}
    b = {"\ue000": 3, "x": 1, "𝄞": 2}
    assert m.encode(a) == m.encode(b) == '[["x","1"],["\ue000","3"],["𝄞","2"]]'
    s = rt.set_codec(rt.nat_codec)
    assert s.encode(rt.set_of_list((10, 9, 1))) == '["1","10","9"]'


def test_structures_with_map_fields_round_trip() -> None:
    # Raft nodes hold `nextIndex`/`matchIndex : HashMap Nat Nat`
    cl = R.simulate(RAFT_CFGS[1], 99, 400)
    text = R.cluster_codec.encode(cl)
    assert '"nextIndex":[[' in text
    assert R.cluster_codec.decode(text) == cl
    node = R.node_init(1, (0, 2))
    dup = R.node_codec.encode(node).replace('"nextIndex":[]', '"nextIndex":[["0","1"],["0","2"]]')
    with pytest.raises(rt.DecodeError, match=r"^\$\.nextIndex: duplicate key in a map$"):
        R.node_codec.decode(dup)


def test_encode_and_decode_values_and_text() -> None:
    item = C.LineItem("a", 1, 2)
    assert C.line_item_codec.encode_value(item) == {"sku": "a", "unitCents": "1", "qty": "2"}
    assert C.line_item_codec.encode(item) == '{"sku":"a","unitCents":"1","qty":"2"}'
    assert C.line_item_codec.decode_value({"sku": "a", "unitCents": "1", "qty": "2", "extra": 1}) == item
    assert C.line_item_codec.decode(b'{"sku":"a","unitCents":"1","qty":"2"}') == item
    assert C.tier_codec.encode("gold") == '"gold"'
    # a field named `tag` is `tag_` (the discriminant is `tag`)
    labeled = G.mk_item("t")
    assert G.labeled_codec.encode(labeled).startswith('{"tag":"item","tag_":"t",')
    assert G.labeled_codec.decode(G.labeled_codec.encode(labeled)) == labeled


def test_nat53_and_int53_are_json_numbers() -> None:
    lease = B.Lease(-(2**53 - 1), 2**53 - 1)
    assert B.lease_codec.encode(lease) == '{"leaseFrom":-9007199254740991,"leaseMs":9007199254740991}'
    assert B.lease_codec.decode(B.lease_codec.encode(lease)) == lease
    # a whole number written with an exponent or a fraction of zero is that number
    assert rt.n53_codec.decode("1e3") == 1000
    assert rt.i53_codec.decode("-2.0") == -2
    n53 = "expected a Nat53 (a whole number from 0 to 2^53 - 1)"
    bad: list[tuple[str, str]] = [
        # numbers are named as JavaScript writes them
        ("1e21", f"$: {n53}, got the number 1e+21"),
        ("0.0000001", f"$: {n53}, got the number 1e-7"),
        ("-1", f"$: {n53}, got the number -1"),
        ("9007199254740992", f"$: {n53}, got the number 9007199254740992"),
        ("123456789012345678901234567890", f"$: {n53}, got the number 1.2345678901234568e+29"),
        ("1e400", f"$: {n53}, got the number Infinity"),
        ("true", f"$: {n53}, got the boolean true"),
        ('"1"', f'$: {n53}, got the string "1"'),
    ]
    for text, message in bad:
        with pytest.raises(rt.DecodeError) as e:
            rt.n53_codec.decode(text)
        assert str(e.value) == message, text
    with pytest.raises(rt.DecodeError) as e:
        B.lease_codec.decode('{"leaseFrom":1.5,"leaseMs":0}')
    assert str(e.value) == "$.leaseFrom: expected an Int53 (a whole number of magnitude below 2^53), got the number 1.5"


def test_decoders_reject_malformed_input_with_the_json_path() -> None:
    bad: list[tuple[rt.Codec[Any], object, str]] = [
        (C.line_item_codec, {"sku": "a", "unitCents": 1, "qty": "2"},
         "$.unitCents: expected a Nat as a string of decimal digits, got the number 1"),
        (C.line_item_codec, {"sku": "a", "qty": "2"}, '$: missing field "unitCents"'),
        (C.line_item_codec, [], "$: expected a LineItem (an object), got an array"),
        (rt.list_codec(C.line_item_codec), [{"sku": "a", "unitCents": "1", "qty": "-2"}],
         '$[0].qty: expected a Nat as a string of decimal digits, got the string "-2"'),
        (rt.nat_codec, "007", '$: expected a Nat as a string of decimal digits, got the string "007"'),
        (rt.int_codec, "-0", '$: expected an Int as a string of decimal digits, got the string "-0"'),
        (rt.uint_codec(8), "256", "$: 256 is out of range for UInt8"),
        (X.shape_codec, {"tag": "square"},
         '$.tag: expected a constructor of Shape ("circle", "rect", "empty"), got the string "square"'),
        (X.shape_codec, {"tag": "rect", "w": "1"}, '$: missing field "h"'),
        (X.shape_codec, {}, '$.tag: expected a constructor of Shape ("circle", "rect", "empty"), got nothing'),
        (C.tier_codec, "platinum", '$: expected a constructor of Tier ("basic", "silver", "gold"), got the string "platinum"'),
        (rt.char_codec, "ab", '$: expected a Char (a string of one code point), got the string "ab"'),
        (rt.char_codec, "\ud800", '$: expected a Char (a string of one code point), got the string "\\ud800"'),
        (rt.string_codec, "x\udc00", "$: a string with a lone surrogate is not a Lean String"),
        (rt.prod_codec(rt.nat_codec, rt.nat_codec), ["1"], "$: expected a pair (an array of 2 elements), got an array"),
        (rt.set_codec(rt.nat_codec), ["1", "1"], "$: duplicate element in a set"),
        (rt.map_codec(rt.nat_codec, rt.bool_codec), [["1", True], ["2"]], "$[1]: expected a [key, value] pair, got an array"),
        (rt.except_codec(rt.string_codec, rt.nat_codec), {"okay": "1"},
         '$: expected an object {"ok": ...} or {"error": ...}, got an object'),
        (P.packet_codec, {"src": "0", "dst": "1", "msg": {"tag": "promise", "b": {"round": "1", "node": "x"}, "accepted": None}},
         '$.msg.b.node: expected a Nat as a string of decimal digits, got the string "x"'),
        # beyond the TypeScript list: keys that are not identifiers, long strings
        (rt.map_codec(rt.string_codec, rt.nat_codec), [["a", True]],
         "$[0][1]: expected a Nat as a string of decimal digits, got the boolean true"),
        (rt.list_codec(rt.bool_codec), [True, None], "$[1]: expected a boolean, got null"),
        # a description is cut at 40 UTF-16 units (here inside a surrogate pair)
        (rt.nat_codec, "x" * 50, f'$: expected a Nat as a string of decimal digits, got the string "{"x" * 40}…"'),
        (rt.nat_codec, "x" * 39 + "𝄞",
         f'$: expected a Nat as a string of decimal digits, got the string "{"x" * 39}\\ud834…"'),
    ]
    for codec, j, message in bad:
        with pytest.raises(rt.DecodeError) as e:
            codec.decode_value(j)
        assert str(e.value) == message, repr(j)
    with pytest.raises(rt.DecodeError) as e:
        rt.unit_codec.decode("nul")
    assert str(e.value).startswith("$: not JSON: ")
    with pytest.raises(rt.DecodeError) as e:
        rt.n53_codec.decode("NaN")
    assert str(e.value).startswith("$: not JSON: ")
    # a key that is not an identifier is quoted in the path
    with pytest.raises(rt.DecodeError) as e:
        rt.decode_field({"a b": 1}, "$", "a b", rt.nat_codec)
    assert str(e.value) == '$["a b"]: expected a Nat as a string of decimal digits, got the number 1'


def test_numbers_past_pythons_4300_digit_limit_decode_and_encode() -> None:
    nines = "9" * 200_000
    assert rt.nat_codec.decode(f'"{nines}"') == 10**200_000 - 1
    assert rt.nat_codec.encode(10**200_000 - 1) == f'"{nines}"'
    assert rt.int_codec.encode(-(10**200_000)) == f'"-1{"0" * 200_000}"'
    assert rt.nat_repr(10**9000 + 7) == "1" + "0" * 8999 + "7"
    with pytest.raises(rt.DecodeError) as e:
        rt.uint_codec(64).decode(f'"{nines}"')
    assert str(e.value) == f"$: {nines} is out of range for UInt64"


def test_decode_errors_carry_path_and_message() -> None:
    with pytest.raises(rt.DecodeError) as e:
        K.money_codec.decode("{}")
    assert isinstance(e.value, ValueError)
    assert (e.value.path, e.value.message) == ("$", 'missing field "cents"')


def test_big_nat_past_cpython_digit_limit() -> None:
    # audit/py F1: CPython limits int <-> str to 4300 digits by default; the
    # codecs and toString must not. Lean's text: toString (2^20000) and
    # 10^4300 - 1 (tests/vectors/semantics.json, `panicStr` cases).
    sem: list[dict[str, Any]] = json.loads((Path(__file__).parent / "../vectors/semantics.json").read_text())
    bigs = [c["result"] for c in sem if c["fn"] == "panicStr" and len(c["result"]) >= 4300]
    assert len(bigs) == 3
    for digits in bigs:
        text = json.dumps(digits)
        for codec in (rt.nat_codec, rt.int_codec):
            n = codec.decode(text)
            assert codec.encode(n) == text
            assert rt.int_codec.encode(-n) == json.dumps("-" + digits)
        with pytest.raises(rt.DecodeError) as e:
            rt.uint_codec(64).decode(text)
        assert str(e.value) == f"$: {digits} is out of range for UInt64"


def test_codecs_restore_the_recursion_limit() -> None:
    # audit/py F7: codecs raised the process-wide limit and restored it, so a
    # small decode in one thread could lower it under another's deep decode;
    # then it was raised once and never lowered. Now it is raised while any
    # codec (or recursive function) runs and restored when the last one
    # returns (rt.deep; recursion_test.py runs the threads)
    import sys

    old = sys.getrecursionlimit()
    try:
        sys.setrecursionlimit(1000)
        assert rt.nat_codec.decode('"1"') == 1
        assert sys.getrecursionlimit() == 1000  # restored
        sys.setrecursionlimit(250_000)
        assert rt.nat_codec.encode(1) == '"1"'
        assert sys.getrecursionlimit() == 250_000  # never lowered
    finally:
        sys.setrecursionlimit(old)


def chain_down(n: int) -> T.Chain:
    """Lean's `Chain.down n` (Fixtures/Trees.lean), built by a loop: the
    generated `chain_down` recurses once per link, past Python's recursion
    limit at 20,000 (docs/limitations.md, "Recursion depth"). The codecs and
    the dataclass methods are what is tested here."""
    c = T.ChainLink(n=0, next=None)
    for i in range(1, n + 1):
        c = T.ChainLink(n=i, next=c)
    return c


def test_json_deeper_than_the_c_parser_goes() -> None:
    # audit/py F6: json.loads/json.dumps recurse in C and stop a few thousand
    # levels deep; valid deeper data round-trips (as in Lean and TypeScript),
    # and hostile nesting is a DecodeError, never a RecursionError
    c = chain_down(20_000)
    text = T.chain_codec.encode(c)
    back = T.chain_codec.decode(text)
    assert T.chain_codec.encode(back) == text
    assert back == c
    # `chain_sum` recurses once per link, past Python's recursion limit
    # (docs/limitations.md, "Recursion depth")
    with pytest.raises(rt.RecursionTooDeepError) as deep:
        T.chain_sum(back)
    assert deep.value.fn == "chain_sum"
    assert T.chain_codec.decode(text.encode()) is not None  # bytes too
    for n in (10_000, 200_000):
        with pytest.raises(rt.DecodeError) as e:
            rt.list_codec(rt.nat_codec).decode("[" * n + "]" * n)
        assert str(e.value) == "$[0]: expected a Nat as a string of decimal digits, got an array"
    with pytest.raises(rt.DecodeError) as e:
        rt.list_codec(rt.nat_codec).decode("[" * 10_000 + "]" * 9_999)
    assert str(e.value).startswith("$: not JSON: ")


def test_encoding_a_lone_surrogate_is_an_error() -> None:
    # audit/py F12: a host string from surrogateescape encoded as raw lone
    # surrogates, which the decoders (like Lean's) reject
    s = b"caf\xe9".decode("utf-8", "surrogateescape")
    with pytest.raises(ValueError, match=r"lone surrogate \(U\+DCE9 at index 3\)"):
        rt.string_codec.encode(s)
    with pytest.raises(ValueError, match="lone surrogate"):
        rt.char_codec.encode("\ud800")
    assert rt.string_codec.encode("café 😀") == '"café 😀"'


def test_eq_hash_repr_of_deep_values() -> None:
    # audit/py F2 (the part in the Python printer): the dataclass ==, hash
    # and repr recurse through C and stopped near 1000 levels; recursive
    # types get iterative ones (rt.deep_eq/deep_hash/deep_repr)
    a, b = chain_down(20_000), chain_down(20_000)
    assert a == b and hash(a) == hash(b)
    assert a != chain_down(19_999)
    assert len({a, b}) == 1
    assert repr(T.chain_down(2)) == repr(T.chain_codec.decode(T.chain_codec.encode(T.chain_down(2))))
    assert repr(a).startswith("ChainLink(n=20000, next=ChainLink(n=19999, next=")
    t = T.tree_path(3)
    assert t == T.tree_path(3) and t != T.tree_path(4) and hash(t) == hash(T.tree_path(3))
