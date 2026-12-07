"""Corpus harness for generated Python: python py.py <generated .py file> <job.json>

Same protocol as ts.mjs: prints a JSON array, per case {"got": ...} or
{"error": ...}. The generated tree is a package (relative imports), so the
module is imported by its dotted path from the tree's parent directory."""

import importlib
import json
import math
import struct
import os
import re
import sys
import traceback

file, job_file = sys.argv[1:3]
with open(job_file) as fh:
    job = json.load(fh)
with open(file) as fh:
    src = fh.read()
m = re.search(r"^def (\w+)\b[^\n]*\n\s*\"\"\"Lean: `" + re.escape(job["fn"]) + "`", src, re.M)
if not m:
    print(json.dumps({"fatal": f"no generated function for {job['fn']}"}))
    sys.exit(0)

# `<root>/corpus/verina/x.py` with `<root>/__init__.py`: walk up to the root package
d = os.path.dirname(os.path.abspath(file))
parts = [os.path.splitext(os.path.basename(file))[0]]
while os.path.exists(os.path.join(d, "__init__.py")):
    parts.insert(0, os.path.basename(d))
    d = os.path.dirname(d)
sys.path.insert(0, d)
f = getattr(importlib.import_module(".".join(parts)), m.group(1))


_F64_CANON_NAN = struct.unpack(">d", (0x7FF8000000000000).to_bytes(8, "big"))[0]


def f64_from_bits(bits):
    # a NaN is Lean's one canonical NaN, whatever payload the bits carried
    # (Lean's decoder canonicalises)
    x = struct.unpack(">d", bits.to_bytes(8, "big"))[0]
    return _F64_CANON_NAN if math.isnan(x) else x


def f64_to_bits(x):
    return int.from_bytes(struct.pack(">d", x), "big")


def kind(t):
    return t if isinstance(t, str) else t["k"]


def dec(t, j):
    k = kind(t)
    if k in ("nat", "int", "uint"):
        return int(j)
    if k == "float":
        return f64_from_bits(int(j, 16))
    if k in ("bool", "string", "char"):
        return j
    if k == "unit":
        return None
    if k in ("list", "array"):
        return tuple(dec(t["of"], x) for x in j)
    if k == "option":
        return None if j is None else dec(t["of"], j)
    if k == "prod":
        return (dec(t["fst"], j[0]), dec(t["snd"], j[1]))
    raise ValueError(f"cannot decode {json.dumps(t)}")


def enc(t, v):
    k = kind(t)
    if k in ("nat", "int", "uint"):
        if type(v) is not int:
            raise TypeError(f"expected int, got {type(v).__name__} {v!r}")
        return str(v)
    if k == "bool":
        if type(v) is not bool:
            raise TypeError(f"expected bool, got {v!r}")
        return v
    if k == "string":
        if type(v) is not str:
            raise TypeError(f"expected str, got {v!r}")
        return v
    if k == "char":
        if type(v) is not str or len(v) != 1:
            raise TypeError(f"expected a one-character str, got {v!r}")
        return v
    if k == "unit":
        return None
    if k == "float":
        if type(v) is not float:
            raise TypeError(f"expected float, got {type(v).__name__} {v!r}")
        return "0x" + format(f64_to_bits(v), "016x")
    if k in ("list", "array"):
        return [enc(t["of"], x) for x in v]
    if k == "option":
        return None if v is None else enc(t["of"], v)
    if k == "prod":
        return [enc(t["fst"], v[0]), enc(t["snd"], v[1])]
    raise ValueError(f"cannot encode {json.dumps(t)}")


out = []
for c in job["cases"]:
    try:
        args = [dec(job["params"][i], a) for i, a in enumerate(c["args"])]
        out.append({"got": enc(job["ret"], f(*args))})
    except (Exception, RecursionError) as e:
        tb = traceback.extract_tb(e.__traceback__)[-2:]
        where = " | ".join(f"{fr.filename}:{fr.lineno} in {fr.name}" for fr in tb)
        out.append({"error": f"{type(e).__name__}: {e}"[:300] + " | " + where})
print(json.dumps(out))
