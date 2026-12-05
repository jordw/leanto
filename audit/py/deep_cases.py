"""Probe.Deep case by case (Lean's values: `== Deep` in probe/.lake/build.log).
    python3 audit/py/deep_cases.py"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from gen.probe import deep as d

def run(label, f):
    try:
        print(f"{label}: {f()}")
    except RecursionError as e:
        print(f"{label}: RecursionError ({e})")

for n in [100, 900, 1200, 3000]:
    t = d.sorted_tree(n)
    run(f"sortedTree {n}: size", lambda: d.tree_size(t))
    run(f"sortedTree {n}: height", lambda: d.tree_height(t))
    run(f"sortedTree {n}: == itself (dataclass __eq__)", lambda: t == d.sorted_tree(n))
    run(f"sortedTree {n}: hash", lambda: hash(t) is not None)
    run(f"sortedTree {n}: repr", lambda: len(repr(t)) > 0)
    run(f"sortedTree {n}: codec round trip", lambda: d.tree_codec.decode(d.tree_codec.encode(t)) == t)
for n in [500, 999, 1500, 5000]:
    run(f"isEven {n}", lambda: d.is_even(n))
for n in [500, 1500, 5000]:
    run(f"chainEq {n} {n}", lambda: d.chain_eq(n, n))
for n in [500, 1500, 5000]:
    run(f"rose spine {n} total", lambda: d.rose_total(d.spine(n)))
for n in [500, 1500]:
    run(f"depthVia {n}", lambda: d.depth_via(n))
