"""Constant-factor costs particular to the Python runtime.
    python3 audit/py/microbench.py"""
import json, sys, timeit
from dataclasses import dataclass, replace
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from gen import leanto_rt as rt

def t(stmt, n=5, **g):
    return min(timeit.repeat(stmt, number=1, repeat=n, globals=g))

xs = tuple(range(200_000))
c = rt.list_codec(rt.nat_codec)
a = t("c.encode(xs)", c=c, xs=xs)
b = t("json.dumps([str(x) for x in xs], separators=(',', ':'))", json=json, xs=xs)
print(f"encode 200k Nats: codec {a*1e3:.0f} ms, plain json.dumps {b*1e3:.0f} ms ({a/b:.1f}x): `_deep` per element")
text = c.encode(xs)
a = t("c.decode(text)", c=c, text=text)
b = t("tuple(int(s) for s in json.loads(text))", json=json, text=text)
print(f"decode 200k Nats: codec {a*1e3:.0f} ms, plain {b*1e3:.0f} ms ({a/b:.1f}x)")

d = {i: i for i in range(100_000)}
m = rt.map_of_list(tuple(d.items()))
keys = list(range(100_000))
a = t("for k in keys: k in m", m=m, keys=keys)
b = t("for k in keys: k in d", d=d, keys=keys)
print(f"100k map_contains: PMap {a*1e3:.1f} ms, dict {b*1e3:.1f} ms ({a/b:.1f}x): a lock per read")
a = t("for k in keys: m.get(-k-1)", m=m, keys=keys)
b = t("for k in keys: d.get(-k-1)", d=d, keys=keys)
print(f"100k map_get misses: PMap {a*1e3:.1f} ms, dict {b*1e3:.1f} ms ({a/b:.1f}x): Mapping.get raises and catches KeyError")

@dataclass(frozen=True, slots=True)
class S:
    a: int; b: int; c: int; d: int; e: int
s = S(1, 2, 3, 4, 5)
a = t("for _ in range(100_000): replace(s, a=9)", replace=replace, s=s)
b = t("for _ in range(100_000): S(a=9, b=s.b, c=s.c, d=s.d, e=s.e)", S=S, s=s)
print(f"100k struct updates: dataclasses.replace {a*1e3:.0f} ms, constructor {b*1e3:.0f} ms ({a/b:.1f}x)")
