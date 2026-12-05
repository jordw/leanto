"""Would a higher recursion limit fix the Python-stack failures in
deep_cases.py? Pure-Python recursion yes (frames are on the heap since
3.11); dataclass `==`/`hash`/`repr` recurse through C and stop at the C
recursion limit regardless.
    python3 audit/py/recursion_limit.py"""
import sys, threading
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from gen.probe import deep as d

sys.setrecursionlimit(1_000_000)
def run(label, f):
    try:
        print(f"{label}: {f()}")
    except RecursionError as e:
        print(f"{label}: RecursionError ({e})")
for n in [5000]:
    t = d.sorted_tree(n)
    run(f"limit 10^6, tree {n}: height", lambda: d.tree_height(t))
    run(f"limit 10^6, tree {n}: ==", lambda: t == d.sorted_tree(n))
    run(f"limit 10^6, tree {n}: hash", lambda: hash(t) != 0)
    run(f"limit 10^6, isEven {n}", lambda: d.is_even(n))
    run(f"limit 10^6, rose spine {n}", lambda: d.rose_total(d.spine(n)))
# in a thread with the default 8 MB thread stack
res = []
th = threading.Thread(target=lambda: res.append(d.tree_height(d.sorted_tree(5000))))
th.start(); th.join()
print("tree height 5000 in a thread:", res)
