# Regression check for codec-name clashes (tests.fixtures.small.Fixtures.CodecClash):
# `leanto gen tests.fixtures.small.Fixtures.CodecClash --emit-schema` must keep the plain
# names of the ordinary types `TrailNat` and `TrailListNat`, give
# `Trail (List Nat)` the separated name `TrailOfListNat`, and refuse
# `Trail Nat` -- its separated name `TrailOfNat` is the ordinary type
# `TrailOfNat`'s plain codec name, which comes first. The schema must
# attach each codec to the type it encodes and no other: every codec name
# in the schema belongs to exactly one type, the refused instantiation
# carries no codec, and each emitted encode function is defined in the
# generated code taking the type it encodes.
#   python tests/genout/codec_clash_check.py <schema.json> <gen root>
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

P = "Small.Fixtures.CodecClash."
single_expected = {
    P + "TrailNat": "TrailNat",
    P + "TrailListNat": "TrailListNat",
    P + "TrailOfNat": "TrailOfNat",
}
schema = json.loads(Path(schema_path).read_text())
types = {t["lean"]: t for t in schema["types"]}

for lean, derived in single_expected.items():
    t = types.get(lean)
    if t is None:
        bad(f"no {lean} type in the CodecClash schema")
        continue
    if "codecs" in t:
        bad(f"{lean} carries a `codecs` list; one instantiation keeps the single `codec` object")
    want = codec_pair(derived)
    for kind in ("encode", "decode"):
        if t.get("codec", {}).get(kind) != want[kind]:
            bad(f"{lean} {kind} names are {t.get('codec', {}).get(kind)}, want {want[kind]}")

trail = types.get(P + "Trail")
refused = P + "Trail Nat"
if trail is None:
    bad("no Trail type in the CodecClash schema")
else:
    # Trail Nat is refused (TrailOfNat took encodeTrailOfNat), so only
    # Trail (List Nat) has a codec: the single `codec` object, no list, and
    # nothing in the schema attaches encodeTrailOfNat to Trail Nat.
    if "codecs" in trail:
        bad("Trail carries a `codecs` list; Trail Nat is refused, so only one instantiation has a codec")
    want = codec_pair("TrailOfListNat")
    for kind in ("encode", "decode"):
        if trail.get("codec", {}).get(kind) != want[kind]:
            bad(f"Trail {kind} names are {trail.get('codec', {}).get(kind)}, want {want[kind]}")
    listed = [e.get("type") for e in trail.get("codecs", [])]
    if refused in listed:
        bad(f"Trail Nat carries a codec entry {listed}; it was refused")

# the schema never attaches a codec to a type it does not encode: in every
# language, each codec name belongs to exactly one type
owner = {}
for t in schema["types"]:
    entries = []
    if "codec" in t:
        entries.append((t["lean"], t["codec"]))
    for e in t.get("codecs", []):
        entries.append((e.get("type"), e))
    for who, entry in entries:
        for kind in ("encode", "decode"):
            for lang, name in entry.get(kind, {}).items():
                key = (lang, kind, name)
                if key in owner and owner[key] != who:
                    bad(f"{lang} {kind} {name!r} is attached to both {owner[key]} and {who}")
                owner[key] = who

# every expected name is defined in the generated code beside the schema
texts = {}
for lang in ("ts", "py", "rb", "go", "java", "rs"):
    root = gen_root / lang
    texts[lang] = "\n".join(p.read_text(errors="ignore")
                              for p in sorted(root.rglob("*")) if p.is_file())
def defined(lang, name):
    return re.search(r"(?<![A-Za-z0-9_])" + re.escape(name) + r"(?![A-Za-z0-9_])", texts[lang]) is not None

for derived in list(single_expected.values()) + ["TrailOfListNat"]:
    for kind in ("encode", "decode"):
        for lang, name in codec_pair(derived)[kind].items():
            if not defined(lang, name):
                bad(f"{lang}: {name!r} ({kind} of {derived}) is not defined in the generated code")

# each emitted TypeScript encode function takes the type it encodes
for derived, ty in [("TrailNat", "TrailNat"), ("TrailListNat", "TrailListNat"),
                    ("TrailOfNat", "TrailOfNat"), ("TrailOfListNat", "Trail<")]:
    if not re.search(r"function encode" + derived + r"\(a: " + re.escape(ty), texts["ts"]):
        bad(f"ts: encode{derived} is not defined taking a {ty}...")

if failures:
    print(f"codec_clash_check: {len(failures)} failure(s)", file=sys.stderr)
    sys.exit(1)
print("codec_clash_check: ordinary names kept, TrailOfListNat emitted, Trail Nat refused, no codec attached to the wrong type")
