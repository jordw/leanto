# Checks the --emit-schema schemas (tests/genout/schema.sh) against the code
# that was generated beside them, and writes the TS and Rust callers the
# shell script then compiles. Every expected name comes from the generated
# code (or the schema), never typed in here: a schema name is right iff the
# generated code defines it, under a definition pattern for that language.
import json, re, subprocess, sys
from pathlib import Path

base = Path(sys.argv[1])
failures = []
def bad(msg):
    failures.append(msg); print(f"FAIL: {msg}", file=sys.stderr)

def load(p):
    return json.loads(Path(p).read_text())

# per-language definition patterns: a type definition, a function definition
TYPE_DEF = {
    "ts":   r"export (?:interface|type) {n}\b",
    "py":   r"(?:class {n}\b|type {n} =)",
    "rb":   r"(?:class {n}\b|module {n}\b)",
    "go":   r"type {n}\b",
    "java": r"(?:record {n}\b|enum {n}\b|interface {n}\b)",
    "rs":   r"pub (?:struct|enum) {n}\b",
}
FN_DEF = {
    "ts":   r"function {n}\b",
    "py":   r"def {n}\(",
    "rb":   r"def {n}\b",
    "go":   r"func {n}\(",
    "java": r"\b{n}\s*\(",
    "rs":   r"pub fn {n}\b",
}
EXT = {"ts": ".ts", "py": ".py", "rb": ".rb", "go": ".go", "java": ".java", "rs": ".rs"}
# files that are the runtime, not the module: names defined there prove nothing
RUNTIME = {
    "ts": {"rt.ts"}, "py": {"rt.py"}, "rb": {"rt.rb"},
    "go": {"rt.go", "num.go", "chars.go", "json.go"},
    "java": {"Rt.java"}, "rs": {"rt.rs", "num.rs", "lib.rs"},
}

def module_texts(root, lang):
    out = []
    for p in sorted(Path(root, lang).rglob("*" + EXT[lang])):
        if p.name in RUNTIME[lang]:
            continue
        out.append(p.read_text(errors="ignore"))
    return "\n".join(out)

def defined(text, pattern, name):
    return re.search(pattern.format(n=re.escape(name)), text) is not None

def word(text, name):
    return re.search(r"(?<![A-Za-z0-9_])" + re.escape(name) + r"(?![A-Za-z0-9_])", text) is not None

def walk_refs(x, refs):
    if isinstance(x, dict):
        if "ref" in x: refs.add(x["ref"])
        for v in x.values(): walk_refs(v, refs)
    elif isinstance(x, list):
        for v in x: walk_refs(v, refs)

def check_ty(t, where):
    if isinstance(t, str):
        if t not in ("nat", "int", "u8", "u16", "u32", "u64", "string", "bool"):
            bad(f"{where}: type spelling {t!r} is not in the grammar")
        return
    if not isinstance(t, dict) or len(t) != 1:
        bad(f"{where}: type {t!r} is not one grammar form"); return
    (k, v), = t.items()
    if k == "param":
        if not isinstance(v, str):
            bad(f"{where}: param {v!r} is not a type parameter name")
    elif k in ("list", "array", "option", "set"):
        check_ty(v, where)
    elif k in ("pair", "except", "map"):
        if not (isinstance(v, list) and len(v) == 2):
            bad(f"{where}: {k} does not hold two types"); return
        check_ty(v[0], where); check_ty(v[1], where)
    elif k == "ref":
        if not isinstance(v, str): bad(f"{where}: ref {v!r} is not a Lean name")
    else:
        bad(f"{where}: type form {k!r} is not in the grammar")

def check_schema(schema, root, expect_codecs):
    where0 = schema["module"]
    if schema.get("schema") != 1:
        bad(f"{where0}: schema version is {schema.get('schema')!r}, not 1")
    codes = set()
    texts = {}
    for f in schema["functions"]:
        codes.update(f["names"])
    for t in schema["types"]:
        codes.update(t["names"])
    for lang in sorted(codes):
        texts[lang] = module_texts(root, lang)
        if not texts[lang]:
            bad(f"{where0}: no generated {lang} code to check names against")
    leans = {t["lean"] for t in schema["types"]}
    refs = set(); walk_refs(schema, refs)
    for r in sorted(refs - leans):
        bad(f"{where0}: ref {r} has no type in the schema (not transitively closed)")
    for f in schema["functions"]:
        if set(f["names"]) != codes:
            bad(f"{where0}.{f['lean']}: names cover {sorted(f['names'])}, not the generated languages {sorted(codes)}")
        for p in f["params"]:
            check_ty(p["type"], f"{where0}.{f['lean']}({p['name']})")
            if set(p.get("pass", {})) != codes:
                bad(f"{f['lean']}({p['name']}): pass covers {sorted(p.get('pass', {}))}, not {sorted(codes)}")
            for lang, how in p.get("pass", {}).items():
                if lang == "rs":
                    if how not in ("owned", "ref", "str", "slice"):
                        bad(f"{f['lean']}({p['name']}): Rust pass {how!r}")
                elif how != "value":
                    bad(f"{f['lean']}({p['name']}): {lang} pass {how!r}, not value")
        check_ty(f["returns"], f"{where0}.{f['lean']} ->")
        for lang, name in f["names"].items():
            if lang in texts and not defined(texts[lang], FN_DEF[lang], name):
                bad(f"{lang}: function {f['lean']} is named {name!r} in the schema but not defined in the generated code")
    for t in schema["types"]:
        if t["kind"] not in ("record", "enum", "union"):
            bad(f"{t['lean']}: kind {t['kind']!r}")
        for lang, name in t["names"].items():
            if lang in texts and not defined(texts[lang], TYPE_DEF[lang], name):
                bad(f"{lang}: type {t['lean']} is named {name!r} in the schema but not defined in the generated code")
        if expect_codecs and "codec" not in t and "codecs" not in t:
            bad(f"{t['lean']}: has no codec in the schema but codecs were generated")
        if not expect_codecs and ("codec" in t or "codecs" in t):
            bad(f"{t['lean']}: has a codec in the schema but --no-codecs was given")
        for co in [t.get("codec", {})] + t.get("codecs", []):
            for kind in ("encode", "decode"):
                for lang, name in co.get(kind, {}).items():
                    if lang in texts and not defined(texts[lang], FN_DEF[lang], name):
                        bad(f"{lang}: codec {kind} of {t['lean']} is named {name!r} in the schema but not defined")
        fields = t.get("fields", [])
        for v in t.get("variants", []):
            fields = fields + v.get("fields", [])
            for lang, name in v["names"].items():
                if lang in texts and not word(texts[lang], name):
                    bad(f"{lang}: variant {t['lean']}.{v['name']} is named {name!r} in the schema but absent from the generated code")
        for fld in fields:
            check_ty(fld["type"], f"{t['lean']}.{fld['name']}")
            for lang, name in fld["names"].items():
                if lang in texts and not word(texts[lang], name):
                    bad(f"{lang}: field {t['lean']}.{fld['name']} is named {name!r} in the schema but absent from the generated code")
    return codes

pricing = load(base / "pricing.json")
check_schema(pricing, base / "pricing", expect_codecs=True)
check_schema(load(base / "names.json"), base / "names", expect_codecs=False)
schemanames = load(base / "schemanames.json")
check_schema(schemanames, base / "schemanames", expect_codecs=True)

# The renamed identifiers, found in the generated code rather than typed
# here: a schema name that was not renamed (Clone rather than the generated
# Clone_) fails the type-definition pattern above, because the generated
# declaration is `pub enum Clone_`. SchemaNames' reserved-word fields are
# checked the same way by the field word search. Its Rust textLen parameter
# is a `str` pass exactly where the wrapper takes `&str`:
rs_text = module_texts(base / "schemanames", "rs")
for f in schemanames["functions"]:
    for p in f["params"]:
        if p["pass"].get("rs") == "str" and "&str" not in rs_text:
            bad(f"{f['lean']}({p['name']}): schema says rs pass str but no &str parameter was generated")

# A TypeScript caller generated from the Pricing schema, referencing every
# function, codec and type name.
ts = pricing
fn_names = [f["names"]["ts"] for f in ts["functions"]]
for t in ts["types"]:
    for kind in ("encode", "decode"):
        fn_names.append(t["codec"][kind]["ts"])
ty_names = [t["names"]["ts"] for t in ts["types"]]
mod = "./" + "/".join(ts["module"].split(".")) + ".ts"
caller = [f'import {{{", ".join(fn_names)}}} from "{mod}";',
          f'import type {{{", ".join(ty_names)}}} from "{mod}";',
          "export const __schemaRefs = [" + ", ".join(fn_names) + "];",
          "export type __SchemaTypeRefs = " + " | ".join(ty_names) + ";\n"]
(base / "pricing" / "ts" / "caller.ts").write_text("\n".join(caller))

# A Rust caller generated from the schema: every function and codec name
# taken as a value, every type name used as a type. The crate is named for
# the module's last part; its modules nest the module's parts in snake_case.
def snake(s):
    return re.sub(r"(?<!^)(?=[A-Z])", "_", s).lower()
parts = [snake(p) for p in ts["module"].split(".")]
rs_fn = [f["names"]["rs"] for f in ts["functions"]]
for t in ts["types"]:
    for kind in ("encode", "decode"):
        rs_fn.append(t["codec"][kind]["rs"])
lines = [f"use {parts[-1]}::" + "::".join(parts) + "::*;", "fn main() {"]
lines += [f"    let _ = {n};" for n in rs_fn]
lines += [f"    let _: Option<{t['names']['rs']}> = None;" for t in ts["types"]]
lines.append("}")
ex = base / "pricing" / "rs" / "examples"
ex.mkdir(parents=True, exist_ok=True)
(ex / "schema_caller.rs").write_text("\n".join(lines) + "\n")

if failures:
    print(f"schema_check: {len(failures)} failure(s)", file=sys.stderr)
    sys.exit(1)
print("schema_check: every name defined, every ref resolved, callers written")
