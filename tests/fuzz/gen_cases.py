#!/usr/bin/env python3
"""Seeded random differential-fuzz cases for Pricing + Billing scalar
functions. Writes cases.jsonl ({fn,args} in Lean's JSON encoding:
Nat/Int as decimal strings, Bool as bool, String as string, List as
array) and exprs.json ({fn: {module, expr}}) where expr is one Lean
term computing every case's answer at once (for a single `leanto eval`
per function). Usage: gen_cases.py <seed> <per_fn> <cases.jsonl> <exprs.json>"""
import json, random, sys

seed = int(sys.argv[1]); per_fn = int(sys.argv[2])
cases_path, exprs_path = sys.argv[3], sys.argv[4]
rng = random.Random(seed)

def nat():
    return rng.choice([0, 1, 2, 3, 7, 10, 99, 100, 101, 999, 10000, 2**53 - 1, 2**53 + 1, rng.randrange(0, 10**6), rng.randrange(0, 10**30)])
def integer():
    return rng.choice([0, 1, -1, 7, -7, 100, -999, rng.randrange(-10**6, 10**6), rng.randrange(-10**25, 10**25)])
def nat_list():
    return [nat() for _ in range(rng.randrange(0, 7))]
def text():
    alphabet = "abcXYZ019 _-"
    return "".join(rng.choice(alphabet) for _ in range(rng.randrange(0, 10)))

def lean_nat(n): return str(n)
def lean_int(n): return f"({n} : Int)" if n < 0 else f"({n} : Int)"
def lean_list(xs, render): return "[" + ", ".join(render(x) for x in xs) + "]"
def lean_str(s): return json.dumps(s)  # ASCII-only fuzz strings: JSON escapes are Lean escapes here

# fn -> (module, qualified Lean name, arg generators, arg Lean renderers)
# The module is what `leanto gen`/`leanto eval` import; the qualified name is
# the declaration's namespace + fn. They differ for Pricing: the module is
# tests.fixtures.small.Fixtures.Pricing but its declarations live in
# Small.Fixtures.Pricing (`leanto eval` elaborates the expr inside the
# module's namespace, so an unqualified name no longer resolves there).
FNS = {
    "basisPoints": ("tests.fixtures.small.Fixtures.Pricing", "Small.Fixtures.Pricing.basisPoints", [nat, nat], [lean_nat, lean_nat]),
    "allocate": ("tests.fixtures.small.Fixtures.Pricing", "Small.Fixtures.Pricing.allocate", [nat, nat_list], [lean_nat, lambda xs: lean_list(xs, lean_nat)]),
    "instalments": ("tests.fixtures.small.Fixtures.Pricing", "Small.Fixtures.Pricing.instalments", [integer, lambda: rng.choice([0, 1, 2, 3, 4, 5, 7, 10, 12])], [lean_int, lean_nat]),
    "isLeap": ("Billing.Calendar", "Billing.isLeap", [nat], [lean_nat]),
    "daysInMonth": ("Billing.Calendar", "Billing.daysInMonth", [nat, nat], [lean_nat, lean_nat]),
    "parseDigits": ("Billing.Calendar", "Billing.parseDigits", [lambda: rng.choice([text(), "", "0", "007", "42", "-3", "12a", "9" * 40])], [lean_str]),
}
def enc(v):
    if isinstance(v, list): return [enc(x) for x in v]
    if isinstance(v, bool): return v
    if isinstance(v, int): return str(v)
    return v

cases, exprs = [], {}
for fn, (mod, qual, gens, renders) in FNS.items():
    calls = []
    for _ in range(per_fn):
        args = [g() for g in gens]
        cases.append({"fn": fn, "args": [enc(a) for a in args]})
        calls.append(qual + " " + " ".join(r(a) for r, a in zip(renders, args)))
    exprs[fn] = {"module": mod, "expr": "[" + ", ".join(calls) + "]"}
with open(cases_path, "w") as f:
    for c in cases: f.write(json.dumps(c) + "\n")
with open(exprs_path, "w") as f:
    json.dump(exprs, f, indent=1)
print(f"{len(cases)} cases, {len(FNS)} functions, seed {seed}")
