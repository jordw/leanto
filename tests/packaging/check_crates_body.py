#!/usr/bin/env python3
"""Validate a crates.io publish body (from bin/crates-upload --dry-run or
from the stub server in crates_upload_stub.py) against the packed .crate
and `cargo metadata` of the unpacked crate.

Usage: check_crates_body.py <body> <crate> <cargo-metadata.json>
       <unpacked-dir> [--authorization TOKEN]

Checks the u32-LE framing, that the trailing bytes are the packed .crate
byte-for-byte (and hash to it), and that the JSON metadata matches cargo
metadata: name, vers, deps (name, version_req, features, optional,
default_features, target, kind, registry, explicit name), features map,
description, license, license_file, repository, documentation, homepage,
readme contents + readme_file, keywords, categories, rust_version,
links, authors, badges.
"""
import argparse
import hashlib
import json
import struct
import sys
from pathlib import Path


def die(msg):
    print(f"check-crates-body: {msg}", file=sys.stderr)
    raise SystemExit(1)


p = argparse.ArgumentParser()
p.add_argument("body")
p.add_argument("crate")
p.add_argument("cargo_metadata")
p.add_argument("unpacked")
p.add_argument("--authorization")
p.add_argument("--request-json", help="stub-recorded request headers to check too")
a = p.parse_args()

body = Path(a.body).read_bytes()
crate = Path(a.crate).read_bytes()
if len(body) < 4:
    die("body shorter than the metadata length prefix")
mlen = struct.unpack_from("<I", body, 0)[0]
if 4 + mlen + 4 > len(body):
    die(f"metadata length {mlen} runs past the body ({len(body)} bytes)")
try:
    meta = json.loads(body[4:4 + mlen])
except ValueError as e:
    die(f"metadata is not JSON: {e}")
clen = struct.unpack_from("<I", body, 4 + mlen)[0]
uploaded = body[8 + mlen:]
if clen != len(uploaded):
    die(f"crate length prefix {clen} != trailing bytes {len(uploaded)}")
if uploaded != crate:
    die("the uploaded bytes differ from the packed .crate "
        f"(uploaded sha256 {hashlib.sha256(uploaded).hexdigest()}, "
        f"packed {hashlib.sha256(crate).hexdigest()})")

cm = json.loads(Path(a.cargo_metadata).read_text())
pkgs = [x for x in cm["packages"] if x["name"] == meta.get("name")]
if len(pkgs) != 1:
    die(f"cargo metadata has no single package named {meta.get('name')!r}")
pkg = pkgs[0]
problems = []


def cmp(field, got, want):
    if got != want:
        problems.append(f"{field}: got {got!r}, cargo metadata says {want!r}")


cmp("name", meta.get("name"), pkg["name"])
cmp("vers", meta.get("vers"), pkg["version"])
cmp("description", meta.get("description"), pkg.get("description"))
cmp("license", meta.get("license"), pkg.get("license"))
cmp("license_file", meta.get("license_file"), pkg.get("license_file"))
cmp("repository", meta.get("repository"), pkg.get("repository"))
cmp("documentation", meta.get("documentation"), pkg.get("documentation"))
cmp("homepage", meta.get("homepage"), pkg.get("homepage"))
cmp("keywords", meta.get("keywords"), pkg.get("keywords") or [])
cmp("categories", meta.get("categories"), pkg.get("categories") or [])
cmp("links", meta.get("links"), pkg.get("links"))
cmp("rust_version", meta.get("rust_version"), pkg.get("rust_version"))
cmp("authors", meta.get("authors"), pkg.get("authors") or [])
cmp("badges", meta.get("badges"), pkg.get("badges") or {})
cmp("features", meta.get("features"), pkg.get("features") or {})
readme_path = pkg.get("readme")
if readme_path:
    want_readme = (Path(a.unpacked) / readme_path).read_text(encoding="utf-8")
    cmp("readme_file", meta.get("readme_file"), readme_path)
    cmp("readme (contents)", meta.get("readme"), want_readme)
else:
    cmp("readme_file", meta.get("readme_file"), None)
    cmp("readme (contents)", meta.get("readme"), None)


def dep_key(d):
    return json.dumps(d, sort_keys=True)


want_deps = []
for d in pkg.get("dependencies") or []:
    want_deps.append({
        "name": d["name"],
        "version_req": d["req"],
        "features": d.get("features") or [],
        "optional": bool(d.get("optional")),
        "default_features": bool(d.get("uses_default_features", True)),
        "target": d.get("target"),
        "kind": d.get("kind") or "normal",
        "registry": d.get("registry"),
        "explicit_name_in_toml": d.get("rename"),
    })


def norm_dep(d):
    return {
        "name": d.get("name"),
        "version_req": d.get("version_req"),
        "features": d.get("features") or [],
        "optional": bool(d.get("optional")),
        "default_features": bool(d.get("default_features", True)),
        "target": d.get("target"),
        "kind": d.get("kind"),
        "registry": d.get("registry"),
        "explicit_name_in_toml": d.get("explicit_name_in_toml"),
    }


if sorted(map(dep_key, map(norm_dep, meta.get("deps") or []))) != \
        sorted(map(dep_key, want_deps)):
    problems.append("deps: got "
                    + json.dumps([norm_dep(d) for d in meta.get("deps") or []], indent=1)
                    + ", cargo metadata says "
                    + json.dumps(want_deps, indent=1))

if a.request_json:
    req = json.loads(Path(a.request_json).read_text())
    cmp("method", req.get("method"), "PUT")
    if not str(req.get("path", "")).endswith("/api/v1/crates/new"):
        problems.append(f"path: got {req.get('path')!r}")
    cmp("content_type", req.get("content_type"), "application/octet-stream")
    if a.authorization is not None:
        cmp("authorization", req.get("authorization"), a.authorization)

if problems:
    for m in problems:
        print(f"check-crates-body: {m}", file=sys.stderr)
    raise SystemExit(1)
print(f"check-crates-body: body ok: {meta['name']} {meta['vers']}, "
      f"{len(uploaded)} crate bytes hash to the packed .crate, metadata "
      "matches cargo metadata")
