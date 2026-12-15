"""The runtime under Python's own conditions (Fixtures/Semantics.lean,
docs/design.md §3.4): threads, and recursion deeper than Python's limit. The
semantics themselves are checked in every language by
Fixtures/Replay/Semantics.lean (replay_test.py)."""

import pytest

from gen import leanto_rt as rt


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


def test_structural_recursion_past_the_limit_is_a_leanto_error() -> None:
    # audit/fuzz FZ-09: Tree.size/Tree.sum (plain structural recursion,
    # Fixtures/Fuzz.lean) on a tree built by host code 50,000 levels deep.
    # Lean runs it; here it passes Python's recursion limit, which leanto
    # leaves alone, and the entry point raises its own error
    # (docs/limitations.md, "Recursion depth")
    from gen.fixtures import fuzz as F

    t: F.Tree = F.TreeLeaf()
    for _ in range(50_000):
        t = F.TreeNode(l=t, v=1, r=F.TreeLeaf())
    with pytest.raises(rt.RecursionTooDeepError) as e:
        F.tree_summary(F.TreeIn(t=t))
    assert e.value.fn == "tree_summary"
