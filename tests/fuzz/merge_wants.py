#!/usr/bin/env python3
"""Merge per-function eval answers (want files: one JSON array per fn,
in case order) into cases.jsonl -> cases_with_want.jsonl."""
import json, sys
cases_path, out_path = sys.argv[1], sys.argv[2]
want_files = sys.argv[3:]
wants = {}
for wf in want_files:
    fn, path = wf.split("=", 1)
    wants[fn] = json.load(open(path))
seen = {}
out = open(out_path, "w")
for line in open(cases_path):
    c = json.loads(line)
    i = seen.get(c["fn"], 0); seen[c["fn"]] = i + 1
    c["want"] = wants[c["fn"]][i]
    out.write(json.dumps(c) + "\n")
out.close()
print("merged", sum(seen.values()), "wants")
