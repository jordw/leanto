# Regression check for a generic type at several instantiations in the schema
# (Leanto/Schema/Schema.lean): `leanto gen tests.fixtures.small.Fixtures.HostTwins
# --emit-schema` must succeed, the Trail type must carry a `codecs` list (not
# the single-instantiation `codec` object) with one entry per instantiation,
# ordered by derived codec name, each naming the generated codec functions in
# every language; Leanto.Step, used at one instantiation, keeps its `codec`.
# The expected names are the ones the generator derives from the type
# arguments (`TrailOfNat`, `TrailOfListNat`); each name is also checked to be
# defined in the generated code beside the schema.
#   python tests/genout/schema_codecs_check.py <schema.json> <gen root>
import json, re, sys
from pathlib import Path

schema_path, gen_root = sys.argv[1], Path(sys.argv[2])
failures = []

def bad(msg):
    failures.append(msg); print(f"FAIL: {msg}", file=sys.stderr)

def names(base):
    snake = re.sub(r"(?<!^)(?=[A-Z])", "_", base).lower()
    return {
        "ts": base,
        "py": snake,
        "rb": snake,
        "go": "E" + base[1:] if base.startswith("e") else "D" + base[1:],
        "java": base,
        "rs": snake,
    }

def codec_pair(derived):
    return {"encode": names("encode" + derived), "decode": names("decode" + derived)}

expected = {
    "Small.Fixtures.HostTwins.Trail Nat": codec_pair("TrailOfNat"),
    "Small.Fixtures.HostTwins.Trail (List Nat)": codec_pair("TrailOfListNat"),
}

schema = json.loads(Path(schema_path).read_text())
types = {t["lean"]: t for t in schema["types"]}

trail = types.get("Small.Fixtures.HostTwins.Trail")
if trail is None:
    bad("no Trail type in the HostTwins schema")
else:
    if "codec" in trail:
        bad("Trail carries a single `codec` object; its two instantiations need a `codecs` list")
    codecs = trail.get("codecs", [])
    if len(codecs) != 2:
        bad(f"Trail carries {len(codecs)} `codecs` entries, want one per instantiation (2)")
    by_type = {e.get("type"): e for e in codecs}
    if set(by_type) != set(expected):
        bad(f"Trail `codecs` types are {sorted(by_type)}, want {sorted(expected)}")
    for ty, want in expected.items():
        entry = by_type.get(ty)
        if entry is None:
            continue
        for kind in ("encode", "decode"):
            if entry.get(kind) != want[kind]:
                bad(f"{ty} {kind} names are {entry.get(kind)}, want {want[kind]}")
    ts_encodes = [e.get("encode", {}).get("ts", "") for e in codecs]
    if ts_encodes != sorted(ts_encodes):
        bad(f"Trail `codecs` are not ordered by derived codec name: {ts_encodes}")

step = types.get("Leanto.Step")
if step is None:
    bad("no Leanto.Step type in the HostTwins schema")
else:
    if "codecs" in step:
        bad("Leanto.Step carries a `codecs` list; one instantiation keeps the single `codec` object")
    want = codec_pair("Step")
    for kind in ("encode", "decode"):
        if step.get("codec", {}).get(kind) != want[kind]:
            bad(f"Step {kind} names are {step.get('codec', {}).get(kind)}, want {want[kind]}")

# every expected name is defined in the generated code beside the schema
texts = {}
for lang in ("ts", "py", "rb", "go", "java", "rs"):
    root = gen_root / lang
    texts[lang] = "\n".join(p.read_text(errors="ignore")
                              for p in sorted(root.rglob("*")) if p.is_file())
def defined(lang, name):
    return re.search(r"(?<![A-Za-z0-9_])" + re.escape(name) + r"(?![A-Za-z0-9_])", texts[lang]) is not None

for ty, want in expected.items():
    for kind in ("encode", "decode"):
        for lang, name in want[kind].items():
            if not defined(lang, name):
                bad(f"{lang}: {name!r} ({kind} of {ty}) is not defined in the generated code")
for kind in ("encode", "decode"):
    for lang, name in codec_pair("Step")[kind].items():
        if not defined(lang, name):
            bad(f"{lang}: {name!r} ({kind} of Leanto.Step) is not defined in the generated code")

if failures:
    print(f"schema_codecs_check: {len(failures)} failure(s)", file=sys.stderr)
    sys.exit(1)
print("schema_codecs_check: Trail codecs per instantiation, Step codec single, all names defined")
