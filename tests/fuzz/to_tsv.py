#!/usr/bin/env python3
"""cases_with_want.jsonl -> TSV for the Java driver: fn, arg0, arg1, wantJSON.
Args are simple decoded values (Nat/Int decimal, String raw, List Nat
comma-joined); want is compact JSON in Lean's encoding."""
import json, sys

def simple(v):
    if isinstance(v, list): return ",".join(simple(x) for x in v)
    if isinstance(v, bool): return "true" if v else "false"
    if v is None: return ""
    return str(v)

for line in open(sys.argv[1]):
    if not line.strip(): continue
    c = json.loads(line)
    cols = [c["fn"]] + [simple(a) for a in c["args"]] + [json.dumps(c["want"], separators=(",", ":"), ensure_ascii=False)]
    sys.stdout.write("\t".join(cols) + "\n")
