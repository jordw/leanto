#!/bin/sh
# Set up leanto in the project in the current directory:
#   curl -sSfL https://raw.githubusercontent.com/jordw/leanto/v0.7.3/init.sh | sh -s -- [options]
# This script only bootstraps. It
#   1. installs a pinned, checksummed elan (in $ELAN_HOME or ~/.elan, no
#      sudo, no shell-profile edits), if you agree;
#   2. writes <dir>/lean-toolchain and a lakefile.toml requiring leanto (a
#      branch, --ref main, is pinned to the commit it names now: a later
#      `lake update` does not move it);
#   3. runs `lake exe leanto init` with all your options, which does the rest:
#      the example rules, specs and proofs, your project's scripts, CI and
#      agent instructions, then builds (leanto with your language's backend
#      only) and generates (see its --help).
# Its own options: --yes (install elan without asking), --dir <dir> (default
# logic), --ref <tag|branch|commit> (leanto's version), --leanto-path <dir> (a
# local checkout instead: its path in lakefile.toml is relative to the file, so
# it builds wherever that layout exists; an absolute one draws a warning),
# --force (replace these two files if they differ).
set -eu
ref=v0.7.3                          # the release this script belongs to
toolchain=leanprover/lean4:v4.36.0  # the Lean version that release supports
dir=logic yes=false force=false path= prev= ref_given=false
for a in "$@"; do
  case "$prev" in --dir) dir=$a;; --ref) ref=$a; ref_given=true;; --leanto-path) path=$a;; esac
  case "$a" in --yes|-y) yes=true;; --force) force=true;;
    -h|--help) echo "init.sh [--yes] [--dir d] [--ref r] [--leanto-path p] [--force] [leanto init options]"
      echo "(the comments at the top of init.sh explain; leanto init --help lists its options)"; exit 0;; esac
  prev=$a
done
die() { echo "init.sh: $*" >&2; exit 1; }
if [ -n "$path" ]; then
  # absolute (pwd -P), as the directory the user named: leanto init runs in
  # $dir, so the value is made absolute here, in its arguments too
  abs=$(cd "$path" 2>/dev/null && pwd -P) || die "--leanto-path $path: no such directory"
  path=$abs
  n=$#; i=0
  while [ "$i" -lt "$n" ]; do
    i=$((i + 1)); a=$1; shift
    if [ "$a" = --leanto-path ]; then
      set -- "$@" "$a" "$abs"; i=$((i + 1)); shift
    else set -- "$@" "$a"; fi
  done
fi
# the path from directory $1 to $2 (both absolute): ../../leanto. leanto init
# writes the same text (Leanto/Scaffold.lean, relativePath; tests/init/path.sh)
relpath() {
  awk -v from="$1" -v to="$2" 'function comps(s, arr,   parts, n, i, k) {
      n = split(s, parts, "/"); k = 0
      for (i = 1; i <= n; i++) if (parts[i] != "") arr[++k] = parts[i]
      return k }
    BEGIN {
      nf = comps(from, f); nt = comps(to, t)
      k = 0; while (k < nf && k < nt && f[k + 1] == t[k + 1]) k++
      out = ""
      for (i = k + 1; i <= nf; i++) out = out "../"
      for (i = k + 1; i <= nt; i++) out = out t[i] "/"
      sub(/\/$/, "", out); if (out == "") out = "."
      print out }'
}

# 1. elan, pinned and checksummed (the same release and sums as
# docker/install-elan.sh and templates/bootstrap.sh; tests/init checks
# they agree). A lake that answers for the wrong Lean version does not
# count, whatever is first on PATH.
ELAN_VERSION=v4.4.0
PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
lean_ver=${toolchain##*v}
lake_ok() {
  # `elan toolchain list` never downloads; a non-elan lake's --version
  # cannot download anything either. (Elan's lake proxy --version
  # WOULD download the pinned toolchain, before the consent below.)
  if [ -x "${ELAN_HOME:-$HOME/.elan}/bin/elan" ]; then
    "${ELAN_HOME:-$HOME/.elan}/bin/elan" toolchain list 2>/dev/null | grep -Fq "$lean_ver"; return
  fi
  command -v lake >/dev/null 2>&1 && ELAN_TOOLCHAIN=$toolchain lake --version 2>/dev/null | grep -q "$lean_ver"
}
installed=false
if ! lake_ok; then
  elan_present=false
  if [ -x "${ELAN_HOME:-$HOME/.elan}/bin/elan" ]; then elan_present=true; fi
  echo "leanto needs elan, Lean's installer and version manager (like rustup or nvm)."
  if $elan_present; then
    echo "Elan is installed in ${ELAN_HOME:-$HOME/.elan}, but not Lean $toolchain: this run"
    echo "downloads only that toolchain (elan itself is left alone)."
  else
    echo "It installs a pinned, checksummed elan into ${ELAN_HOME:-$HOME/.elan} without sudo and"
    echo "does not edit your shell profile; each project's lean-toolchain picks the Lean version."
  fi
  echo "The first run downloads elan and Lean $toolchain (a few minutes), then it is cached."
  if ! $yes; then
    printf 'Install elan now? [y/N] '
    ans=$( (read -r a </dev/tty && echo "$a") 2>/dev/null ) || ans=
    case "$ans" in y|Y|yes) ;; *) echo; die "rerun with --yes, or install elan yourself: https://lean-lang.org/install";; esac
  fi
  if $elan_present; then
    # elan is already there (maybe a newer one): install only the
    # missing toolchain, never elan over it
    echo "init.sh: downloading Lean $toolchain into ${ELAN_HOME:-$HOME/.elan} (first use only)..."
    ELAN_TOOLCHAIN=$toolchain lake --version >/dev/null 2>&1 || die "downloading Lean $toolchain failed (network?); check the connection and rerun init.sh"
    lake_ok || die "elan is installed, but its lake does not answer for $toolchain"
  else
  case "$(uname -s)-$(uname -m)" in
    Linux-x86_64)  target=x86_64-unknown-linux-gnu;   sum=0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2 ;;
    Linux-aarch64) target=aarch64-unknown-linux-gnu;  sum=45cde3006f82f98804c94cf2ca4949d117060a5f3cc8afa62f523759947ee21f ;;
    Darwin-arm64)  target=aarch64-apple-darwin;       sum=27af24edeace839730e8c9119783f12d5f694327d4771605021ca09db1ab0a87 ;;
    *) die "no pinned elan for $(uname -s)-$(uname -m); install elan yourself: https://lean-lang.org/install" ;;
  esac
  sum=${LEANTO_ELAN_SUM:-$sum}
  tmpd=$(mktemp -d) || die "mktemp failed"
  if [ -n "${LEANTO_ELAN_TARBALL:-}" ]; then
    cp "$LEANTO_ELAN_TARBALL" "$tmpd/elan.tar.gz" || { rm -rf "$tmpd"; die "cannot read LEANTO_ELAN_TARBALL=$LEANTO_ELAN_TARBALL"; }
  else
    curl -sSfL -o "$tmpd/elan.tar.gz" \
      "https://github.com/leanprover/elan/releases/download/$ELAN_VERSION/elan-$target.tar.gz" \
      || { rm -rf "$tmpd"; die "downloading elan $ELAN_VERSION failed (network?); check the connection and rerun init.sh"; }
  fi
  if command -v sha256sum >/dev/null 2>&1; then printf '%s  %s\n' "$sum" "$tmpd/elan.tar.gz" | sha256sum -c - >/dev/null 2>&1; ok=$?
  else printf '%s  %s\n' "$sum" "$tmpd/elan.tar.gz" | shasum -a 256 -c - >/dev/null 2>&1; ok=$?; fi
  if [ $ok != 0 ]; then rm -rf "$tmpd"; die "elan download failed its checksum: refusing to run it; rerun init.sh"; fi
  tar -xzf "$tmpd/elan.tar.gz" -C "$tmpd" || { rm -rf "$tmpd"; die "elan download is not a readable tarball; rerun init.sh"; }
  ELAN_HOME="${ELAN_HOME:-$HOME/.elan}" "$tmpd/elan-init" -y --no-modify-path --default-toolchain none || { rm -rf "$tmpd"; die "elan's installer failed; rerun init.sh"; }
  rm -rf "$tmpd"
  ELAN_TOOLCHAIN=$toolchain lake --version >/dev/null 2>&1 || true
  lake_ok || die "elan installed, but its lake does not answer for $toolchain"
  installed=true
  fi
fi

# 2. the smallest Lean project that can run leanto
here=$(pwd)
mkdir -p "$dir"
url=${LEANTO_GIT_URL:-https://github.com/jordw/leanto.git}
# the [[require]]'s source (leanto init writes the same text)
require_src() {
  if [ -n "$path" ]; then echo "path = \"$(relpath "$(cd "$dir" && pwd -P)" "$path")\""; return; fi
  # a branch moves: require the commit it names now
  sha=$(git ls-remote "$url" "refs/heads/$ref" 2>/dev/null | cut -f1) || sha=
  if [ ${#sha} = 40 ] && [ ${#ref} != 40 ]; then
    echo "init.sh: --ref $ref is a branch: requiring its current commit, $sha" >&2
    printf '%s\n' "git = \"$url\"" "# --ref $ref, pinned to the commit it named. To update, run init.sh --ref $ref" \
      "# again, or put a tag or commit here and run \`lake update leanto\`." "rev = \"$sha\""
  else printf '%s\n' "git = \"$url\"" "rev = \"$ref\""; fi
}
pkg=$(basename "$dir" | tr -c 'A-Za-z0-9\n' '_')
if [ -f "$dir/lean-toolchain" ] && [ "$(cat "$dir/lean-toolchain")" != "$toolchain" ] && ! $force; then
  die "$dir/lean-toolchain says $(cat "$dir/lean-toolchain"), leanto needs $toolchain (--force replaces it)"
fi
echo "$toolchain" > "$dir/lean-toolchain"
if [ -f "$dir/lakefile.toml" ] && ! grep -q '^name = "leanto"' "$dir/lakefile.toml" && ! $force; then
  die "$dir/lakefile.toml exists and does not require leanto (--force replaces it)"
fi
rewrote_require=false
if [ ! -f "$dir/lakefile.toml" ] || ! grep -q '^name = "leanto"' "$dir/lakefile.toml"; then
  src=$(require_src)
  printf 'name = "%s"\n\n[[require]]\nname = "leanto"\n%s\n' "$pkg" "$src" > "$dir/lakefile.toml"
elif [ -n "$path" ] || { $ref_given && grep -Eq 'rev = "v[0-9]+\.[0-9]+\.[0-9]+"' "$dir/lakefile.toml"; }; then
  # an explicit --ref/--leanto-path on an existing host is an upgrade:
  # point its [[require]] at the requested leanto (a plain rerun keeps
  # the host's pin). Without this the old leanto-init would run again.
  src=$(require_src)
  reqtmp=$(mktemp -d) || die "mktemp failed"
  printf '%s\n' "$src" > "$reqtmp/src"
  awk -v srcfile="$reqtmp/src" '
    /^\[\[require\]\]/ { req = 1; skipped = 0 }
    /^\[/ && !/^\[\[require\]\]/ { req = 0 }
    req && skipped == 0 && /^name = "leanto"/ {
      print
      while ((getline line < srcfile) > 0) print line
      close(srcfile)
      skipped = 1
      next
    }
    skipped && req && (/^(git|rev|path) = /) { prevgit = ($0 ~ /^git = /); next }
    skipped && req && prevgit && /^#/ { next }
    { prevgit = 0; print }' "$dir/lakefile.toml" > "$reqtmp/lakefile.toml" \
    && mv "$reqtmp/lakefile.toml" "$dir/lakefile.toml"
  rm -rf "$reqtmp"
  rewrote_require=true
  echo "init.sh: updated the leanto requirement in $dir/lakefile.toml (explicit --ref/--leanto-path)"
fi
# a lakefile that requires leanto from an absolute path (this run's, or an
# earlier one) builds on this machine only (leanto init warns the same way)
lfpath=$(awk '/^[ \t]*name = "leanto"[ \t]*$/ { f = 1; next }
  /^[ \t]*\[/ { f = 0 }
  f && /^[ \t]*path = "/ { sub(/^[ \t]*path = "/, ""); sub(/"[ \t]*$/, ""); print; exit }' "$dir/lakefile.toml")
case "$lfpath" in /*) echo "init.sh: warning: lakefile.toml requires leanto from $lfpath (an absolute path of this machine): other machines and CI cannot build it; commit a git \`rev\` instead" >&2 ;; esac

# 3. the rest, in Lean (the first run downloads Lean and builds leanto: a few minutes)
if $rewrote_require; then (cd "$dir" && lake update leanto >/dev/null 2>&1) || true; fi
cd "$dir"
lake env true >/dev/null 2>&1 || true    # clones leanto (git), writes the manifest
echo "init.sh: running lake exe leanto init in $dir/ (the first time, Lake downloads Lean $toolchain and builds leanto)"
lake exe leanto init --host "$here" --dir "$dir" "$@" || { s=$?
  # a leanto without `init` prints its general usage for `init --help`; one
  # with it, init's own. Only then is the version the problem.
  if [ $s = 2 ] && [ -z "$path" ] && [ "$ref" != main ] \
     && ! lake exe leanto init --help 2>&1 | grep -q 'usage: leanto init'; then
    echo "init.sh: leanto $ref predates leanto init: try --ref main" >&2
  fi
  exit $s; }
# elan was installed without touching any shell profile, so this
# shell's parent has no lake on PATH yet (the generated scripts find
# it through logic/bootstrap.sh anyway)
if $installed; then
  echo
  echo "init.sh: elan is installed; to run lake yourself, add ${ELAN_HOME:-$HOME/.elan}/bin to PATH (or open a new terminal if your profile does)"
fi
