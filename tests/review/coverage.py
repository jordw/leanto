"""How much of the real specs `leanto review` reads (not part of a lane).

  python tests/review/coverage.py <name>=<review.json> ...

Per source: specs, complete, partial, unsupported as N of total and a
percent, and the constructs behind the Lean that stayed Lean, most common
first. `--specs` also lists each partial spec with what stayed Lean.
Produce the JSON with `leanto review <modules> --format json` (dev package:
`Specs proposals Proofs Examples`; apps/billing and apps/refund: `Specs Proofs`,
from the app's directory).
"""
import collections
import json
import re
import sys


def construct(text):
    t = text.strip()
    if t.startswith("fun ") or t.startswith("λ"):
        return "a lambda (fun x => …)"
    if t.startswith("match "):
        return "match"
    if t.startswith("if ") or " then " in t and " else " in t:
        return "if … then … else"
    if re.search(r"\[[^\]]*\]$", t) and not t.startswith("["):
        return "indexing (xs[i])"
    if " ∈ " in t:
        return "membership in a Set, map or other non-List type (x ∈ s)"
    if t.startswith("toString"):
        return "a class method (toString)"
    if " ++ " in t:
        return "append on a type other than List or String"
    if t.startswith("Except.") or t.startswith("Option.") or t.startswith("some") or t.startswith("none"):
        return "an Except / Option constructor whose type is not determined"
    return "other"


args = [a for a in sys.argv[1:] if not a.startswith("--")]
total = collections.Counter()
kinds = collections.Counter()
rows = []
for a in args:
    name, path = a.split("=", 1)
    d = json.load(open(path))
    t = d["totals"]
    n = t["total"]
    rows.append((name, n, t["complete"], t["partial"], t["unsupported"]))
    for k in ("total", "complete", "partial", "unsupported"):
        total[k] += t[k]
    for s in d["specs"]:
        if "--specs" in sys.argv and s["rendering"] != "complete":
            print(f"{name}: {s['name']} [{s['rendering']}]")
            for f in s["fallbacks"]:
                print(f"    ⟦Lean: {f[:110]}⟧")
        for f in s["fallbacks"]:
            kinds[construct(f)] += 1


def pct(x, n):
    return f"{x} of {n} ({100 * x / n:.0f}%)" if n else "0 of 0"


print(f"{'source':<22} {'complete':<18} {'partial':<18} {'unsupported'}")
for name, n, c, p, u in rows:
    print(f"{name:<22} {pct(c, n):<18} {pct(p, n):<18} {pct(u, n)}")
n = total["total"]
print(f"{'all':<22} {pct(total['complete'], n):<18} {pct(total['partial'], n):<18} {pct(total['unsupported'], n)}")
print("\nWhat stayed Lean (pieces, not specs), most common first:")
for k, v in kinds.most_common():
    print(f"  {v:3}  {k}")
