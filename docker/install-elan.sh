#!/bin/sh
# Install elan at a pinned release, checksummed: the Dockerfile and the
# workflows (.github/workflows/release.yml, lean-latest.yml) use it instead of
# piping elan-init.sh from elan's master branch into sh, which installs
# whatever elan release is newest, unchecked. It installs no Lean toolchain:
# elan downloads the one lean-toolchain names on first use.
#   docker/install-elan.sh            # into $ELAN_HOME (default ~/.elan)
# To move to a newer elan: set ELAN_VERSION and the three sums from the
# release's assets (each asset's sha256 digest on its GitHub release page).
set -eu
ELAN_VERSION=v4.4.0
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64)  target=x86_64-unknown-linux-gnu
                 sum=0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2 ;;
  Linux-aarch64) target=aarch64-unknown-linux-gnu
                 sum=45cde3006f82f98804c94cf2ca4949d117060a5f3cc8afa62f523759947ee21f ;;
  Darwin-arm64)  target=aarch64-apple-darwin
                 sum=27af24edeace839730e8c9119783f12d5f694327d4771605021ca09db1ab0a87 ;;
  *) echo "install-elan: no pinned elan for $(uname -s)-$(uname -m)" >&2; exit 1 ;;
esac
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
curl -sSfL -o "$tmp/elan.tar.gz" \
  "https://github.com/leanprover/elan/releases/download/$ELAN_VERSION/elan-$target.tar.gz"
if command -v sha256sum > /dev/null; then
  echo "$sum  $tmp/elan.tar.gz" | sha256sum -c - > /dev/null
else
  echo "$sum  $tmp/elan.tar.gz" | shasum -a 256 -c - > /dev/null
fi
tar -xzf "$tmp/elan.tar.gz" -C "$tmp"
"$tmp/elan-init" -y --no-modify-path --default-toolchain none
