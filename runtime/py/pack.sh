#!/bin/sh
# Build the PyPI package leanto-runtime (runtime/py/pyproject.toml) into
# <out-dir>: the sdist leanto_runtime-<v>.tar.gz and the wheel
# leanto_runtime-<v>-py3-none-any.whl. Prints both paths, one per line, and
# nothing else on stdout. Runs in the dev container, which has python -m build
# and twine (docker/Dockerfile): `sh runtime/py/pack.sh <out-dir>`. bin/release
# calls it there, and the release workflow publishes what it writes
# (docs/releasing.md). Nothing is written to runtime/py: the package is built
# in a fresh temporary directory, with the repository's LICENSE copied in
# (setuptools includes a LICENSE in the project root).
# --no-isolation: the build uses the image's setuptools, because the container
# has no network (proposals/pypi-package.md).
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$1"
out="$(cd "$1" && pwd)"
stage="$(mktemp -d "${TMPDIR:-/tmp}/leanto-pypi.XXXXXX")"
trap 'rm -rf "$stage"' EXIT INT TERM

src="$stage/src"
mkdir -p "$src"
cp -r "$here/leanto_rt" "$here/pyproject.toml" "$here/README.md" "$here/../../LICENSE" "$src/"
# the sdist first, then the wheel built from it (python -m build's default)
python -m build --no-isolation --outdir "$stage/dist" "$src" >&2

n="$(ls "$stage/dist" | wc -l | tr -d ' ')"
if [ "$n" != 2 ]; then
  echo "runtime/py/pack.sh: the build wrote $n files, expected 2 (an sdist and a wheel)" >&2
  exit 1
fi
python -m twine check --strict "$stage"/dist/* >&2

for f in "$stage"/dist/*; do
  cp "$f" "$out/"
  echo "$out/$(basename "$f")"
done
