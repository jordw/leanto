"""Recursion (audit/py F2, F7; Fixtures/HostValues.lean): importing generated
code leaves the recursion limit alone; a function that recurses raises it
while it runs and restores it when the last such call returns, in any
thread; recursion through a lambda and through `List.map` over a nested
inductive runs as deep as in Lean (no calls back from C, whose own limit is
a few thousand). Answers from Lean (tests/vectors/hostvalues.json)."""

import json
import subprocess
import sys
import threading
from pathlib import Path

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


def test_recursion_through_a_lambda_runs_deep() -> None:
    # before: RecursionError near 300 levels (and, with the limit raised,
    # near 1,500 through C)
    old = sys.getrecursionlimit()
    assert H.depth_via(20_000) == int(LEAN["depthVia 20000"])
    assert sys.getrecursionlimit() == old  # restored


def test_recursion_through_map_over_a_nested_inductive_runs_deep() -> None:
    r = H.spine(20_000)
    assert H.rose_total(r) == int(LEAN["total (spine 20000)"])
    assert H.rose_depth(r) == int(LEAN["depth (spine 20000)"])


def test_the_limit_is_raised_while_any_thread_needs_it() -> None:
    # audit/py F7: one thread's call returning must not lower the limit under
    # another's deep call
    old = sys.getrecursionlimit()
    errors: list[BaseException] = []
    stop = threading.Event()

    def shallow() -> None:
        while not stop.is_set():
            H.depth_via(3)
            rt.nat_codec.decode('"1"')

    def deep() -> None:
        try:
            for _ in range(5):
                assert H.depth_via(20_000) == int(LEAN["depthVia 20000"])
        except BaseException as e:  # noqa: BLE001 (reported below)
            errors.append(e)

    t1 = threading.Thread(target=shallow)
    t2 = threading.Thread(target=deep)
    t1.start()
    t2.start()
    t2.join()
    stop.set()
    t1.join()
    assert errors == []
    assert sys.getrecursionlimit() == old
