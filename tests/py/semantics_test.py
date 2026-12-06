"""Semantics every runtime must preserve (Fixtures/Semantics.lean, docs/design.md
§3.4; port of tests/ts/semantics.test.ts): Nat truncating subtraction, division
by zero, Euclidean Int division, UIntN wrapping and shifts modulo the width,
String.length in code points, an enum switch into a join point, simultaneous
assignment, closures in loops. Replays every case of
tests/vectors/semantics.json, whose expected values Lean computed
(tests/vectors/Semantics.lean)."""

import json
from collections.abc import Callable
from pathlib import Path
from typing import Any

from gen import leanto_rt as rt
from gen.fixtures import semantics as S

CASES: list[dict[str, Any]] = json.loads((Path(__file__).parent / "../vectors/semantics.json").read_text())


def nat(v: Any) -> int:
    return rt.int_codec.decode_value(v)  # past the 4300-digit limit of int(str)


def nats(v: Any) -> tuple[int, ...]:
    return tuple(int(s) for s in v)


def pairs(v: Any) -> tuple[tuple[int, int], ...]:
    return tuple((int(k), int(x)) for k, x in v)


def enc(v: Any) -> Any:
    """Encodes a generated value back into the vectors' JSON form."""
    if v is None or isinstance(v, bool) or isinstance(v, str):
        return v
    if isinstance(v, int):
        return str(v)
    if isinstance(v, tuple | list):
        return [enc(x) for x in v]  # pyright: ignore[reportUnknownVariableType]
    raise TypeError(f"cannot encode {v!r}")


def flat(t: Any, width: int) -> list[Any]:
    """Flattens a right-nested `A × B × …` of `width` components."""
    out: list[Any] = []
    for _ in range(width - 1):
        out.append(enc(t[0]))
        t = t[1]
    out.append(enc(t))
    return out


FNS: dict[str, Callable[[list[Any]], Any]] = {
    "natArith": lambda a: flat(S.nat_arith(nat(a[0]), nat(a[1])), 5),
    "natCmp": lambda a: flat(S.nat_cmp(nat(a[0]), nat(a[1])), 4),
    "natShifts": lambda a: flat(S.nat_shifts(nat(a[0]), nat(a[1])), 2),
    "natBits": lambda a: flat(S.nat_bits(nat(a[0]), nat(a[1])), 3),
    "natPow": lambda a: flat(S.nat_pow(nat(a[0]), nat(a[1])), 2),
    "intArith": lambda a: flat(S.int_arith(nat(a[0]), nat(a[1])), 5),
    "intCmp": lambda a: flat(S.int_cmp(nat(a[0]), nat(a[1])), 2),
    "intUnary": lambda a: flat(S.int_unary(nat(a[0])), 3),
    "u8Arith": lambda a: flat(S.u8_arith(nat(a[0]), nat(a[1])), 5),
    "u8Bits": lambda a: flat(S.u8_bits(nat(a[0]), nat(a[1])), 5),
    "u8Cmp": lambda a: flat(S.u8_cmp(nat(a[0]), nat(a[1])), 2),
    "u8Unary": lambda a: flat(S.u8_unary(nat(a[0])), 2),
    "u8OfNat": lambda a: enc(S.u8_of_nat(nat(a[0]))),
    "u16Arith": lambda a: flat(S.u16_arith(nat(a[0]), nat(a[1])), 5),
    "u16Bits": lambda a: flat(S.u16_bits(nat(a[0]), nat(a[1])), 5),
    "u16Cmp": lambda a: flat(S.u16_cmp(nat(a[0]), nat(a[1])), 2),
    "u16Unary": lambda a: flat(S.u16_unary(nat(a[0])), 2),
    "u16OfNat": lambda a: enc(S.u16_of_nat(nat(a[0]))),
    "u32Arith": lambda a: flat(S.u32_arith(nat(a[0]), nat(a[1])), 5),
    "u32Bits": lambda a: flat(S.u32_bits(nat(a[0]), nat(a[1])), 5),
    "u32Cmp": lambda a: flat(S.u32_cmp(nat(a[0]), nat(a[1])), 2),
    "u32Unary": lambda a: flat(S.u32_unary(nat(a[0])), 2),
    "u32OfNat": lambda a: enc(S.u32_of_nat(nat(a[0]))),
    "u64Arith": lambda a: flat(S.u64_arith(nat(a[0]), nat(a[1])), 5),
    "u64Bits": lambda a: flat(S.u64_bits(nat(a[0]), nat(a[1])), 5),
    "u64Cmp": lambda a: flat(S.u64_cmp(nat(a[0]), nat(a[1])), 2),
    "u64Unary": lambda a: flat(S.u64_unary(nat(a[0])), 2),
    "u64OfNat": lambda a: enc(S.u64_of_nat(nat(a[0]))),
    "u64PairsEq": lambda a: enc(S.u64_pairs_eq(nats(a[0]), nats(a[1]))),
    "strLen": lambda a: enc(S.str_len(a[0])),
    "pick": lambda a: enc(S.pick(a[0], nat(a[1]))),
    "swapLoop": lambda a: flat(S.swap_loop(nat(a[0]), nat(a[1]), nat(a[2])), 2),
    "captureLoop": lambda a: enc(S.capture_loop(nats(a[0]))),
    "closures": lambda a: enc(S.closures(nats(a[0]))),
    "selfRefs": lambda a: enc(S.self_refs(nats(a[0]))),
    "adders": lambda a: enc(S.adders(nats(a[0]), nat(a[1]))),
    "pickers": lambda a: enc(S.pickers(nats(a[0]), nat(a[1]))),
    # a `Char` is a `str` of one code point
    "strChars": lambda a: enc(S.str_chars(a[0])),
    "strOfChars": lambda a: enc(S.str_of_chars(tuple(a[0]))),
    "strUpper": lambda a: enc(S.str_upper(a[0])),
    "strPush": lambda a: flat(S.str_push(a[0], a[1]), 2),
    "strSplitOn": lambda a: enc(S.str_split_on(a[0], a[1])),
    "charsOps": lambda a: flat(S.chars_ops(a[0], a[1]), 3),
    "charCode": lambda a: enc(S.char_code(a[0])),
    "charOfNat": lambda a: enc(S.char_of_nat(nat(a[0]))),
    "charCmp": lambda a: flat(S.char_cmp(a[0], a[1]), 3),
    "charVsLits": lambda a: flat(S.char_vs_lits(a[0]), 3),
    "charClass": lambda a: flat(S.char_class(a[0]), 6),
    "charCase": lambda a: flat(S.char_case(a[0]), 3),
    # panics return the type's default
    "bangs": lambda a: flat(S.bangs(nats(a[0]), nat(a[1])), 3),
    "arrBang": lambda a: enc(S.arr_bang(tuple(a[0]), nat(a[1]))),
    "optBang": lambda a: enc(S.opt_bang(None if a[0] is None else nat(a[0]))),
    "panicStr": lambda a: enc(S.panic_str(nat(a[0]))),
    "panicTail": lambda a: enc(S.panic_tail(nats(a[0]))),
    "panicChar": lambda a: enc(S.panic_char(a[0])),
    "setOps": lambda a: flat(S.set_ops(nats(a[0]), nats(a[1])), 3),
    "distinctChars": lambda a: flat(S.distinct_chars(a[0]), 2),
    "foldrOps": lambda a: flat(S.foldr_ops(nats(a[0])), 2),
    "idxOps": lambda a: flat(S.idx_ops(nats(a[0])), 4),
    "setAlgebra": lambda a: flat(S.set_algebra(nats(a[0]), nats(a[1])), 6),
    "mapAlgebra": lambda a: flat(S.map_algebra(pairs(a[0]), pairs(a[1])), 3),
    "orderFree": lambda a: flat(S.order_free(nats(a[0]), tuple((k, int(x)) for k, x in a[1])), 7),
    "valueKeys": lambda a: flat(S.value_keys(pairs(a[0]), tuple((k, int(x)) for k, x in a[1])), 6),
}


def test_every_vector_matches_lean() -> None:
    failures: list[str] = []
    for c in CASES:
        f = FNS.get(c["fn"])
        if f is None:
            failures.append(f"unknown fn {c['fn']}")
            continue
        try:
            actual = f(c["args"])
        except Exception as e:  # noqa: BLE001 - reported as a failure
            actual = f"raised {e!r}"
        if actual != c["result"]:
            failures.append(f"{c['fn']}({json.dumps(c['args'])}): expected {json.dumps(c['result'])}, "
                            f"got {json.dumps(actual)}")
    assert failures == []
    assert len(CASES) > 7000


def test_utf8_cache_is_thread_safe() -> None:
    # external review: the runtime's cache of UTF-8 encodings (String.Pos
    # primitives) evicted with next(iter(dict)) while other threads changed
    # the dict: RuntimeError "dictionary changed size during iteration"
    import sys
    import threading

    from gen import leanto_rt as rt

    errors: list[str] = []

    def work(k: int) -> None:
        strs = ["é" * (i % 7 + 1) + str(k) + str(i) for i in range(50)]
        try:
            for r in range(2000):
                for s in strs[r % 50 : r % 50 + 3]:
                    assert rt.string_utf8_size(s) == len(s.encode())
        except BaseException as e:  # noqa: BLE001 - reported below
            errors.append(repr(e))

    old = sys.getswitchinterval()
    sys.setswitchinterval(1e-6)
    try:
        ts = [threading.Thread(target=work, args=(k,)) for k in range(8)]
        for t in ts:
            t.start()
        for t in ts:
            t.join()
    finally:
        sys.setswitchinterval(old)
    assert errors == []


def test_structural_recursion_thousands_deep() -> None:
    # audit/fuzz FZ-09: Tree.size/Tree.sum (plain structural recursion,
    # Fixtures/Fuzz.lean) on a tree built by host code 50,000 levels deep:
    # Python's default limit (1000) stopped it; Lean runs it
    from gen.fixtures import fuzz as F

    t: F.Tree = F.TreeLeaf()
    for _ in range(50_000):
        t = F.TreeNode(l=t, v=1, r=F.TreeLeaf())
    s = F.tree_summary(F.TreeIn(t=t))
    assert (s.size, s.sum) == (50_000, 50_000)
