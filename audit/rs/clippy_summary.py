"""Summarise clippy's JSON messages (audit/rs/clippy.sh) by lint."""
import json, collections, sys
c = collections.Counter(); where = collections.defaultdict(collections.Counter); ex = {}
for l in open(sys.argv[1]):
    try: m = json.loads(l)
    except Exception: continue
    if m.get('reason') != 'compiler-message': continue
    d = m['message']; code = (d.get('code') or {}).get('code')
    if not code: continue
    sp = [s for s in d['spans'] if s['is_primary']]
    f = sp[0]['file_name'] if sp else '?'
    c[code] += 1
    where[code]['rt.rs' if f.endswith('rt.rs') else 'lean.rs' if f.endswith('lean.rs') else 'generated'] += 1
    ex.setdefault(code, f"{f}:{sp[0]['line_start'] if sp else 0}")
print(f"{sum(c.values())} diagnostics on tests/rs/gen (count, lint, by file kind, first example)")
for k, v in c.most_common():
    print(f"{v:5} {k:42} {dict(where[k])} {ex[k]}")
