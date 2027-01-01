"""See held-maps.sh."""
import copy, pickle, random
from held.py import rt
from held.py.tests.fixtures.machine import held_maps as h

N = rt.Node


def refused(f, *args):
    try:
        f(*args)
    except (TypeError, ValueError):
        return True
    return False


# a value that isn't of its type: at the top, below, a key, a size, and what is no node; the second time too
for bad in (N(1, "a", -1, None, None), N(2, "b", 1, N(1, "a", None, None, None), None), N(1, 2, 3, None, None), N(-1, "a", 1, None, None), N(2, "b", 1, None, "c")):
    for _ in range(2):
        assert refused(h.find, bad, "a") and refused(h.total, h.Box(bad)) and refused(h.put, h.Box(bad), "a", 1), bad
good = h.put(h.Box(None), "a", 1).counts
assert not refused(h.find, good, "a") and not refused(h.total, h.Box(good))
# one that passed as another type
assert refused(h.has, rt.Set(good), "a") and not refused(h.has, rt.Set(N(1, "a", True, None, None)), "a")
assert refused(h.nest, N(1, 1, N(1, "a", (-3, None), None, None), None, None)) and not refused(h.nest, N(1, 1, N(1, "a", (3, None), None, None), None, None))
# a copy is another value
for make in (copy.copy, lambda x: pickle.loads(pickle.dumps(x))):
    other = make(good)
    assert other == good and repr(other) == repr(good) and hash(other) == hash(good)
    other.val = -1
    assert refused(h.find, other, "a")
assert not refused(h.deep, None) and not refused(h.deep, rt.Some(None)) and not refused(h.deep, rt.Some(3))
assert refused(h.deep, rt.Some(-1)) and refused(h.deep, rt.Some("3")) and refused(h.deep, 3)

r = random.Random(1)
passing, failing = [None], []
for i in range(20000):
    # (a map no more than 7 deep, which `size` says here: an error shows the whole)
    kids = [(k, no) for k, no in ((r.choice(failing[-20:]), True) if failing and r.random() < 0.05 else (r.choice(passing[-30:]), False) for _ in range(2)) if k is None or k.size < 7]
    val = -1 if r.random() < 0.03 else i
    fails = val < 0 or any(no for _, no in kids)
    left, right = ([k for k, _ in kids] + [None, None])[:2]
    m = N(1 + max(left.size if left else 0, right.size if right else 0), str(i), val, left, right)
    (failing if fails else passing).append(m)
    for m, fails in ((m, fails), (r.choice(passing), False), *(((r.choice(failing), True),) if failing else ())):
        if r.random() < 0.6:
            assert refused(h.find, m, "a") == fails, i
print("Python refuses what isn't of its type in a map")
