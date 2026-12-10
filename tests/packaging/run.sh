#!/bin/sh
# The Python runtime's PyPI package (runtime/py/pack.sh), built and installed
# the way a user gets it from the release: run by lane py (tests/lanes/py.sh)
# in the dev container, from the repository root: `run.sh <scratch dir>`.
#   1. pack.sh builds the sdist and the wheel into the scratch directory
#      (pack.sh runs twine check --strict on them); the wheel holds
#      leanto_rt/__init__.py and py.typed, and its metadata names
#      leanto-runtime at this version, Requires-Python >=3.12, no dependencies
#   2. a fresh venv installs the wheel from its file (no index): leanto_rt
#      prints VERSION, which must be lakefile.toml's version
#   3. two trees generated with --runtime package (Examples.Cart and
#      Examples.Semver) import that installed leanto_rt: pyright --strict
#      accepts them, and they import under python -W error (require_version runs)
#   4. code naming another leanto version fails pyright, and fails to load
# Not checked here: the release's own files (tests/packaging/verify-pypi.sh
# checks the index's install), and what PyPI does with an upload.
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
d="$(mkdir -p "$1/packaging" && cd "$1/packaging" && pwd)"
rm -rf "$d"/*
version="$(sed -n 's/^version = "\(.*\)"/\1/p' "$root/lakefile.toml")"
[ -n "$version" ] || { echo "packaging: no version in lakefile.toml"; exit 1; }

# 1. the two files, built and checked (pack.sh prints their paths, and
# nothing else on stdout)
out="$d/dist"
printed="$(sh "$root/runtime/py/pack.sh" "$out")"
sdist="$out/leanto_runtime-$version.tar.gz"
wheel="$out/leanto_runtime-$version-py3-none-any.whl"
want="$(printf '%s\n' "$sdist" "$wheel" | sort)"
[ "$printed" = "$want" ] || { echo "packaging: pack.sh printed:"; echo "$printed"; echo "expected:"; echo "$want"; exit 1; }
[ "$(ls "$out" | wc -l | tr -d ' ')" = 2 ] || { echo "packaging: $out holds: $(ls "$out" | paste -sd' ' -)"; exit 1; }
python - "$version" "$sdist" "$wheel" <<'PY'
import sys, tarfile, zipfile

version, sdist, wheel = sys.argv[1], sys.argv[2], sys.argv[3]

with zipfile.ZipFile(wheel) as z:
    names = set(z.namelist())
    for need in ["leanto_rt/__init__.py", "leanto_rt/py.typed",
                 f"leanto_runtime-{version}.dist-info/METADATA",
                 f"leanto_runtime-{version}.dist-info/licenses/LICENSE"]:
        if need not in names:
            sys.exit(f"packaging: the wheel has no {need}")
    meta = z.read(f"leanto_runtime-{version}.dist-info/METADATA").decode().splitlines()
for line in ["Name: leanto-runtime", f"Version: {version}", "Requires-Python: >=3.12", "License-Expression: MIT"]:
    if line not in meta:
        sys.exit(f"packaging: the wheel's METADATA lacks {line!r}")
if any(line.startswith("Requires-Dist:") for line in meta):
    sys.exit("packaging: the wheel declares dependencies (the runtime has none)")

with tarfile.open(sdist) as t:
    names = t.getnames()
for need in [f"leanto_runtime-{version}/LICENSE", f"leanto_runtime-{version}/README.md",
             f"leanto_runtime-{version}/leanto_rt/py.typed"]:
    if need not in names:
        sys.exit(f"packaging: the sdist has no {need}")
print(f"packaging: sdist and wheel of leanto-runtime {version}: the metadata and the files are as expected")
PY

# 2. a fresh venv, the wheel from its file
cd "$d"
python -m venv "$d/venv"
"$d/venv/bin/pip" install -q --no-index --disable-pip-version-check "$wheel"
got="$("$d/venv/bin/python" -c 'import leanto_rt as rt; print(rt.VERSION)')"
[ "$got" = "$version" ] || { echo "packaging: the installed leanto_rt.VERSION is '$got', expected '$version'"; exit 1; }
echo "packaging: installed from the wheel file, leanto_rt.VERSION is $got"

# 3. generated code against the installed package
app="$d/app"
mkdir -p "$app"
for m in Cart Semver; do
  lower="$(echo "$m" | tr '[:upper:]' '[:lower:]')"
  (cd "$root/dev" && lake exe leanto gen "Examples.$m" --to py --out "$app/${lower}_gen" \
    --runtime package > /dev/null)
done
if find "$app" -name 'leanto_rt.py' | grep -q .; then echo "packaging: a runtime file was written"; exit 1; fi
printf '{ "typeCheckingMode": "strict", "pythonVersion": "3.12", "venvPath": "%s", "venv": "venv" }\n' "$d" \
  > "$app/pyrightconfig.json"
pyright -p "$app/pyrightconfig.json" > "$d/pyright.txt" || { cat "$d/pyright.txt"; echo "packaging: pyright --strict rejected the generated code"; exit 1; }
(cd "$app" && "$d/venv/bin/python" -W error -c \
  'import cart_gen.examples.cart, semver_gen.examples.semver; print("packaging: the two generated trees import")')

# 4. another version: pyright rejects it, and loading fails (the same edit
# tests/runtimes/run.sh makes)
sed -i "s/^rt.require_version(\"$version\")\$/rt.require_version(\"0.0.0\")/" "$app/cart_gen/examples/cart.py"
grep -q 'require_version("0.0.0")' "$app/cart_gen/examples/cart.py" \
  || { echo "packaging: the version check was not found in the generated code"; exit 1; }
if pyright -p "$app/pyrightconfig.json" > "$d/mismatch.txt" 2>&1; then
  echo "packaging: pyright accepted code generated by another leanto version"; exit 1
fi
grep -q "Literal\['0.0.0'\]" "$d/mismatch.txt" || { cat "$d/mismatch.txt"; exit 1; }
if (cd "$app" && "$d/venv/bin/python" -W error -c 'import cart_gen.examples.cart' > "$d/load.txt" 2>&1); then
  echo "packaging: code generated by another leanto version loaded"; exit 1
fi
grep -q "generated by leanto 0.0.0" "$d/load.txt" || { cat "$d/load.txt"; exit 1; }
echo "packaging: leanto-runtime $version from its wheel: pyright --strict and -W error over two trees; another version fails both"
