#!/bin/sh
# Written by leanto init: run a command with this project's pinned Lean
# toolchain, provisioning it first if needed. Usage: bootstrap.sh <cmd>...
# (bin/logic and the logic:* npm scripts call it; you usually run those.)
#
# What it does, in order:
#   1. reads the Lean version from the lean-toolchain beside this script;
#   2. reuses an existing compatible elan in $ELAN_HOME (default
#      ~/.elan) -- a warm cache needs no network and no consent;
#   3. otherwise asks (interactive terminal) or checks consent
#      (LEANTO_BOOTSTRAP_YES=1, or CI=true, counts as yes) before
#      downloading anything, then installs a pinned, checksummed elan
#      and the pinned Lean toolchain into $ELAN_HOME. Concurrent first
#      runs wait for one installation instead of racing it.
# It never edits shell profiles, pins, or a project's lakefile, never
# uses sudo, and puts this project's lake first on PATH for the command
# it runs (so another lake earlier on PATH cannot shadow the pin).
# All of its own messages go to stderr. Environment overrides for CI
# and tests: ELAN_HOME, LEANTO_BOOTSTRAP_YES, LEANTO_HOST_COMMAND (the
# host command to name in error messages), LEANTO_ELAN_TARBALL (a local
# elan tarball instead of downloading) and LEANTO_ELAN_SUM (its expected
# sha256; the pinned sums below are the default).
set -eu

ELAN_VERSION=v4.4.0
script_dir=$(CDPATH="" cd -- "$(dirname -- "$0")" && pwd -P)
toolchain_file="$script_dir/lean-toolchain"
host_cmd=${LEANTO_HOST_COMMAND:-bootstrap.sh}
die() { echo "bootstrap: $*" >&2; exit 1; }
[ -f "$toolchain_file" ] || die "no lean-toolchain beside $script_dir: run 'leanto init' (or ./init.sh) in this project first"
want=$(sed -n '1p' "$toolchain_file" | tr -d ' \t\r')
[ -n "$want" ] || die "$toolchain_file is empty: pin a Lean version, e.g. leanprover/lean4:v4.36.0"
lean_ver=$(printf '%s' "$want" | sed -e 's|^leanprover/lean4:||' -e 's|^v||')
case "$lean_ver" in
  ''|*[!0-9.]*|*.*.*.*) die "$toolchain_file says '$want': expected a Lean release like leanprover/lean4:v4.36.0" ;;
esac

elan_home=${ELAN_HOME:-$HOME/.elan}
export ELAN_HOME="$elan_home"
tmp=
lockdir="$elan_home/.leanto-bootstrap.lock"
locked=false
cleanup() {
  if [ -n "$tmp" ]; then rm -rf "$tmp"; fi
  if $locked; then rmdir "$lockdir" 2>/dev/null || true; fi
}
trap cleanup EXIT INT TERM

consent() {
  # consent <what>: yes in the environment or at an interactive prompt,
  # no (with the retry command) otherwise
  case "${LEANTO_BOOTSTRAP_YES:-}" in 1|true|yes) return 0 ;; esac
  case "${CI:-}" in true) return 0 ;; esac
  if [ -t 0 ] && [ -t 2 ]; then
    printf '%s\n' "bootstrap: $host_cmd needs Lean $want, which is not installed yet." \
      "It will download elan and Lean into $elan_home (no sudo, no shell-profile changes;" >&2
    printf 'the first build can take a few minutes). Install now? [y/N] ' >&2
    ans=
    read -r ans </dev/tty 2>/dev/null || ans=
    case "$ans" in y|Y|yes|YES) return 0 ;; esac
  fi
  echo "bootstrap: $want is not installed, and downloading it needs your consent." >&2
  echo "bootstrap: rerun with: LEANTO_BOOTSTRAP_YES=1 $host_cmd" >&2
  echo "bootstrap: (or install elan yourself: https://lean-lang.org/install)" >&2
  exit 2
}

lock() {
  mkdir -p "$elan_home"
  n=0
  while ! mkdir "$lockdir" 2>/dev/null; do
    n=$((n + 1))
    if [ "$n" -gt 600 ]; then die "timed out waiting for another bootstrap to finish ($lockdir); if none is running, remove it and retry"; fi
    sleep 1
  done
  locked=true
}

unlock() {
  if $locked; then rmdir "$lockdir" 2>/dev/null || true; locked=false; fi
}

verify() {
  # the pinned lake answers for itself, whatever else is on PATH
  out=$(ELAN_TOOLCHAIN="$want" "$elan_home/bin/lake" --version 2>&1) || die "$host_cmd: the toolchain in $elan_home does not run ($out); try again, or remove $elan_home/toolchains/$want"
  case "$out" in
    *"$lean_ver"*) ;;
    *) echo "bootstrap: $elan_home/bin/lake says '$out'" >&2
       die "$host_cmd: expected Lean $lean_ver (from $toolchain_file), got a different version; fix the pin or $elan_home" ;;
  esac
}

install_elan() {
  case "$(uname -s)-$(uname -m)" in
    Linux-x86_64)  target=x86_64-unknown-linux-gnu;   sum=0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2 ;;
    Linux-aarch64) target=aarch64-unknown-linux-gnu;  sum=45cde3006f82f98804c94cf2ca4949d117060a5f3cc8afa62f523759947ee21f ;;
    Darwin-arm64)  target=aarch64-apple-darwin;       sum=27af24edeace839730e8c9119783f12d5f694327d4771605021ca09db1ab0a87 ;;
    *) die "no pinned elan for $(uname -s)-$(uname -m); install elan yourself (https://lean-lang.org/install), then rerun $host_cmd" ;;
  esac
  sum=${LEANTO_ELAN_SUM:-$sum}
  command -v tar >/dev/null 2>&1 || die "tar not found: install it, then rerun $host_cmd"
  tmp=$(mktemp -d)
  echo "bootstrap: downloading elan $ELAN_VERSION into $elan_home (first run only)..." >&2
  if [ -n "${LEANTO_ELAN_TARBALL:-}" ]; then
    cp "$LEANTO_ELAN_TARBALL" "$tmp/elan.tar.gz" || die "cannot read LEANTO_ELAN_TARBALL=$LEANTO_ELAN_TARBALL"
  else
    command -v curl >/dev/null 2>&1 || die "curl not found: install curl (or elan: https://lean-lang.org/install), then rerun $host_cmd"
    curl -sSfL -o "$tmp/elan.tar.gz" \
      "https://github.com/leanprover/elan/releases/download/$ELAN_VERSION/elan-$target.tar.gz" \
      || die "$host_cmd: downloading elan failed (network?); check the connection and rerun $host_cmd"
  fi
  if command -v sha256sum >/dev/null 2>&1; then
    printf '%s  %s\n' "$sum" "$tmp/elan.tar.gz" | sha256sum -c - >/dev/null 2>&1 \
      || die "elan download failed its checksum: refusing to run it; delete $tmp and rerun $host_cmd"
  else
    printf '%s  %s\n' "$sum" "$tmp/elan.tar.gz" | shasum -a 256 -c - >/dev/null 2>&1 \
      || die "elan download failed its checksum: refusing to run it; rerun $host_cmd"
  fi
  tar -xzf "$tmp/elan.tar.gz" -C "$tmp" || die "elan download is not a readable tarball; rerun $host_cmd"
  ELAN_HOME="$elan_home" "$tmp/elan-init" -y --no-modify-path --default-toolchain none \
    || die "elan's installer failed; rerun $host_cmd (a partial install in $elan_home is replaced on retry)"
  rm -rf "$tmp"; tmp=
  [ -x "$elan_home/bin/lake" ] || die "elan installed, but $elan_home/bin/lake is missing; rerun $host_cmd"
}

# ---- ensure the pinned toolchain, under a lock so concurrent first
# runs install once and the rest reuse it. A warm cache skips consent
# and the network entirely.
# presence is checked with `elan toolchain list`, never by running
# lake: elan's lake proxy would download the toolchain on --version,
# which must not happen before consent
if [ -x "$elan_home/bin/elan" ] && "$elan_home/bin/elan" toolchain list 2>/dev/null | grep -Fq "$lean_ver"; then
  :
elif [ ! -x "$elan_home/bin/elan" ] && [ -x "$elan_home/bin/lake" ] && ELAN_TOOLCHAIN="$want" "$elan_home/bin/lake" --version 2>/dev/null | grep -Fq "$lean_ver"; then
  : # a lake with no elan beside it is not elan's proxy: asking its version downloads nothing
else
  consent
  lock
  # re-check under the lock: the run ahead of us may have installed it
  if ! { [ -x "$elan_home/bin/elan" ] && "$elan_home/bin/elan" toolchain list 2>/dev/null | grep -Fq "$lean_ver"; }; then
    [ -x "$elan_home/bin/lake" ] || install_elan
    echo "bootstrap: downloading Lean $want (first run only)..." >&2
    ELAN_TOOLCHAIN="$want" "$elan_home/bin/lake" --version >/dev/null 2>&1 \
      || die "$host_cmd: downloading Lean $want failed (network?); check the connection and rerun $host_cmd"
  fi
fi
verify
unlock
trap - EXIT INT TERM

[ $# -ge 1 ] || { echo "usage: bootstrap.sh <command> [args...]" >&2; exit 2; }
PATH="$elan_home/bin:$PATH"
export PATH ELAN_TOOLCHAIN="$want"
# Lake's progress lines are for a terminal: before leanto (`lake exe`) -q leaves them out, and keeps errors. `lake build` builds your own
# files: what Lean says of those is shown whole
if [ "$1" = lake ] && { [ -n "${CI:-}" ] || [ ! -t 2 ]; }; then
  for a in "$@"; do
    case "$a" in exe) shift; set -- lake -q "$@"; break;; build) break;; esac
  done
fi
exec "$@"
