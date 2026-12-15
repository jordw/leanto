"""Recursion (audit/py F2, F7; Fixtures/HostValues.lean): importing generated
code leaves the recursion limit alone, and so does calling it. Recursion
through a lambda and through `List.map` over a nested inductive gives Lean's
answers (tests/vectors/hostvalues.json) at small depths; past Python's limit
the entry point host code called raises `rt.RecursionTooDeepError` naming
itself (docs/limitations.md, "Recursion depth"), and the limit is unchanged.
"""

import json
import subprocess
import sys
import threading
from pathlib import Path

import pytest

from gen import leanto_rt as rt
from gen.fixtures import host_values as H

LEAN: dict[str, str] = {
    c["call"]: c["result"]
    for c in json.loads((Path(__file__).parent / "../vectors/hostvalues.json").read_text())
}


def test_importing_generated_code_changes_no_limit() -> None:
    # before: importing raised the process's limit to 200,000 for good
    code = ("import sys; before = sys.getrecursionlimit(); "
            "import gen.fixtures.host_values, gen.examples.raft, gen.lean; "
            "assert sys.getrecursionlimit() == before, sys.getrecursionlimit()")
    subprocess.run([sys.executable, "-W", "error", "-c", code], check=True, cwd=Path(__file__).parent)


def test_recursion_through_a_lambda() -> None:
    old = sys.getrecursionlimit()
    assert H.depth_via(200) == int(LEAN["depthVia 200"])
    with pytest.raises(rt.RecursionTooDeepError) as e:
        H.depth_via(20_000)
    assert e.value.fn == "depth_via"
    assert str(e.value).startswith("leanto: recursion too deep in depth_via (stack limit of Python")
    assert sys.getrecursionlimit() == old  # unchanged


def test_recursion_through_map_over_a_nested_inductive() -> None:
    r = H.spine(200)
    assert H.rose_total(r) == int(LEAN["total (spine 200)"])
    assert H.rose_depth(r) == int(LEAN["depth (spine 200)"])
    deep = H.spine(20_000)  # a `for` loop in Lean: a loop here too
    with pytest.raises(rt.RecursionTooDeepError) as e:
        H.rose_total(deep)
    assert e.value.fn == "rose_total"


def test_codecs_and_calls_in_other_threads_leave_the_limit() -> None:
    # audit/py F7: one thread's codec call returning must not lower the
    # limit under another's (the codecs raise it while they run: rt.deep)
    old = sys.getrecursionlimit()
    errors: list[BaseException] = []
    stop = threading.Event()

    def shallow() -> None:
        while not stop.is_set():
            H.depth_via(3)
            rt.nat_codec.decode('"1"')

    def other() -> None:
        try:
            for _ in range(5):
                assert H.depth_via(200) == int(LEAN["depthVia 200"])
        except BaseException as e:  # noqa: BLE001 (reported below)
            errors.append(e)

    t1 = threading.Thread(target=shallow)
    t2 = threading.Thread(target=other)
    t1.start()
    t2.start()
    t2.join()
    stop.set()
    t1.join()
    assert errors == []
    assert sys.getrecursionlimit() == old
