"""Values host code makes (Fixtures/HostValues.lean; docs/guide.md, "Values
host code makes"): a value that is no value of its Lean type is a named
error (rt.InvalidValueError, a ValueError and a TypeError) where it enters,
nested values included, never a wrong answer; a map the host keeps is copied
where it enters, so changing it later changes nothing. Answers for valid
inputs come from Lean (tests/vectors/hostvalues.json, from
tests/vectors/HostValues.lean)."""

import json
from collections.abc import Callable
from pathlib import Path
from typing import cast

import pytest

from gen import leanto_rt as rt
from gen.fixtures import host_values as H

LEAN: dict[str, str] = {
    c["call"]: c["result"]
    for c in json.loads((Path(__file__).parent / "../vectors/hostvalues.json").read_text())
}


def lean(call: str) -> int:
    return int(LEAN[call])


def bad(fn: Callable[[], object], match: str) -> None:
    with pytest.raises(rt.InvalidValueError, match=match) as e:
        fn()
    # one error class a host can catch either way
    assert isinstance(e.value, ValueError) and isinstance(e.value, TypeError)


def test_valid_values_give_leans_answers() -> None:
    assert H.half(7) == lean("half 7")
    assert H.total((1, 2, 3)) == lean("total [1, 2, 3]")
    assert H.item_qty(H.Item(name="pen", qty=2)) == lean("itemQty pen 2")
    assert H.opt_total((1, 2)) == lean("optTotal (some [1, 2])")
    assert H.opt_total(None) == lean("optTotal none")
    assert H.color_code("green") == lean("colorCode green")
    assert H.shout("café") == LEAN["shout café"]
    assert H.box_bump(H.Box(val=41)) == lean("boxBump 41")
    assert H.order_size(H.sample()) == lean("orderSize sample")


def test_a_negative_or_bool_nat_is_an_error() -> None:
    # before: half(-1) was -1 // 2 = -1, total((1, True)) was 2, Item(qty=-1)
    # was kept and used: answers no Lean value gives
    bad(lambda: H.half(-1), r"half\(n\): -1 is not a Nat")
    bad(lambda: H.half(True), r"half\(n\): True is not a Nat")
    bad(lambda: H.half(cast(int, 2.0)), r"half\(n\): 2.0 is not a Nat")
    bad(lambda: H.Item(name="pen", qty=-1), r"Item.qty: -1 is not a Nat")
    bad(lambda: H.Item(name="pen", qty=False), r"Item.qty: False is not a Nat")


def test_nested_values_are_checked() -> None:
    bad(lambda: H.total((1, -2, 3)), r"total\(xs\)\[1\]: -2 is not a Nat")
    bad(lambda: H.total((1, True)), r"total\(xs\)\[1\]: True is not a Nat")
    bad(lambda: H.total(cast(tuple[int, ...], [1, 2])), r"total\(xs\): \[1, 2\] is not a List/Array \(a tuple\)")
    bad(lambda: H.opt_total((1, -1)), r"opt_total\(o\)\[1\]: -1 is not a Nat")
    bad(lambda: H.color_code(cast(H.Color, "blue")), r"color_code\(c\): 'blue' is not a Color \(one of 'red', 'green'\)")
    bad(lambda: H.item_qty(cast(H.Item, H.Box(val=2))), r"item_qty\(i\): Box\(val=2\) is not a Item")
    # a field of a structure inside a list inside a structure
    item = H.Item(name="pen", qty=1)
    ok = {"pen": 1}
    bad(lambda: H.Order(items=(item, cast(H.Item, "pen")), counts=(), extra=None, color="red", stock=ok, shelves=()),
        r"Order.items\[1\]: 'pen' is not a Item")
    bad(lambda: H.Order(items=(item,), counts=(0, -5), extra=None, color="red", stock=ok, shelves=()),
        r"Order.counts\[1\]: -5 is not a Nat")
    bad(lambda: H.Order(items=(), counts=(), extra=(-1,), color="red", stock=ok, shelves=()),
        r"Order.extra\[0\]: -1 is not a Nat")
    bad(lambda: H.Order(items=(), counts=(), extra=None, color=cast(H.Color, "blue"), stock=ok, shelves=()),
        r"Order.color: 'blue' is not a Color")
    bad(lambda: H.Order(items=(), counts=(), extra=None, color="red", stock={"pen": -1}, shelves=()),
        r"Order.stock\['pen'\]: -1 is not a Nat")
    bad(lambda: H.Order(items=(), counts=(), extra=None, color="red", stock=ok, shelves=(("top", {"pen": -3}),)),
        r"Order.shelves\[0\]\[1\]\['pen'\]: -3 is not a Nat")
    # under a type parameter: checked where the argument is known (Box[int])
    bad(lambda: H.box_bump(H.Box(val=-1)), r"box_bump\(b\).val: -1 is not a Nat")
    bad(lambda: H.box_get(H.Box(val={"a": -1}), "a"), r"box_get\(b\).val\['a'\]: -1 is not a Nat")


def test_lone_surrogates_are_an_error() -> None:
    # a str from surrogateescape (file names, environment) is no Lean String
    s = b"caf\xe9".decode("utf-8", "surrogateescape")
    bad(lambda: H.shout(s), r"shout\(s\): 'caf\\udce9' is not a String: it has a lone surrogate \(U\+DCE9 at index 3\)")
    bad(lambda: H.Item(name=s, qty=1), r"Item.name: .* lone surrogate")
    bad(lambda: H.Named(str_="\ud800", int_=1), r"Named.str_: .* lone surrogate \(U\+D800 at index 0\)")
    bad(lambda: rt.string_codec.encode(s), r"'caf\\udce9' is not a String: it has a lone surrogate \(U\+DCE9 at index 3\)")


def test_a_map_the_host_keeps_is_copied() -> None:
    # before: the host's dict was kept inside a tuple or a Box, so changing
    # it later changed what generated code read (Lean: 1)
    d = {"a": 1}
    p = H.keep_pair((1, d))
    d["a"] = 99
    assert H.pair_get(p, "a") == lean("pairGet (keepPair (1, a=1)) a")

    d = {"a": 1}
    b = H.keep_box(H.Box(val=d))
    d["a"] = 99
    assert H.box_get(b, "a") == lean("boxGet (keepBox a=1) a")

    # a map inside a pair inside a list field of a structure host code builds
    shelf = {"pen": 3}
    o = H.Order(items=(H.Item(name="pen", qty=2),), counts=(1, 2), extra=None, color="green",
                stock={"pen": 5}, shelves=(("top", shelf),))
    shelf["pen"] = 99
    assert H.shelf_get(o, 0, "pen") == lean("shelfGet sample 0 pen")
    assert H.order_size(o) == lean("orderSize sample")
    assert H.order_codec.encode(o) == H.order_codec.encode(H.sample())


def test_values_generated_code_made_are_taken_as_they_are() -> None:
    # a PMap leanto made is not copied again; a structure is not walked again
    o = H.sample()
    assert H.keep_pair((1, o.stock))[1] is o.stock
    assert H.keep_box(H.Box(val=o.stock)).val is o.stock
