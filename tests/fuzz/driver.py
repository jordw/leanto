# Differential fuzz driver (Python): see driver.mts for the protocol.
# Args: <pricing-py-gen-root> <billing-py-gen-root> <cases.jsonl>
import importlib, importlib.util, json, sys

def load_as(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod

def load_pkg(pkg, root):
    spec = importlib.util.spec_from_file_location(pkg, root + "/__init__.py", submodule_search_locations=[root])
    mod = importlib.util.module_from_spec(spec)
    sys.modules[pkg] = mod
    spec.loader.exec_module(mod)
    return mod

load_pkg("pricinggen", sys.argv[1])
prt = importlib.import_module("pricinggen.rt")
pricing = importlib.import_module("pricinggen.small.fixtures.pricing")
load_pkg("billinggen", sys.argv[2])
billing = importlib.import_module("billinggen.billing")
F = {
    "basisPoints": lambda a: pricing.basis_points(int(a[0]), int(a[1])),
    "allocate": lambda a: ("list", pricing.allocate(int(a[0]), prt.list_of([int(x) for x in a[1]]))),
    "instalments": lambda a: ("list", pricing.instalments(int(a[0]), int(a[1]))),
    "isLeap": lambda a: billing.is_leap(int(a[0])),
    "daysInMonth": lambda a: billing.days_in_month(int(a[0]), int(a[1])),
    "parseDigits": lambda a: billing.parse_digits(a[0]),
}
def enc(v):
    if isinstance(v, tuple) and len(v) == 2 and v[0] == "list":
        return [str(x) if isinstance(x, int) else x for x in prt.array(v[1])]
    if isinstance(v, bool): return v
    if isinstance(v, int): return str(v)
    if v is None: return None
    if isinstance(v, (list, tuple)): return [enc(x) for x in v]
    return str(v)

bad = n = 0
for line in open(sys.argv[3]):
    if not line.strip(): continue
    c = json.loads(line); n += 1
    got = enc(F[c["fn"]](c["args"]))
    if got != c["want"]:
        bad += 1
        if bad <= 5: print("DIFF", c["fn"], c["args"], "got", got, "Lean", c["want"])
print(f"fuzz-py: {n - bad} of {n} agree with Lean")
sys.exit(1 if bad else 0)
