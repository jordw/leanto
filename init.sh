#!/bin/sh
# Set up leanto in the project in the current directory:
#   curl -sSfL https://raw.githubusercontent.com/jordw/leanto/v0.5.0/init.sh | sh -s -- [options]
# This script only bootstraps. It
#   1. installs elan, Lean's version manager (in ~/.elan, no sudo), if you agree;
#   2. writes <dir>/lean-toolchain and a lakefile.toml requiring leanto (a
#      branch, --ref main, is pinned to the commit it names now: a later
#      `lake update` does not move it);
#   3. runs `lake exe leanto-init` with all your options, which does the rest:
#      the example rules, specs and proofs, your project's scripts, CI and
#      agent instructions, then builds (leanto with your language's backend
#      only) and generates (see its --help).
# Its own options: --yes (install elan without asking), --dir <dir> (default
# logic), --ref <tag|branch|commit> (leanto's version), --leanto-path <dir> (a
# local checkout instead), --force (replace these two files if they differ).
set -eu
ref=v0.5.0                          # the release this script belongs to
toolchain=leanprover/lean4:v4.36.0  # the Lean version that release supports
dir=logic yes=false force=false path= prev=
for a in "$@"; do
  case "$prev" in --dir) dir=$a;; --ref) ref=$a;; --leanto-path) path=$a;; esac
  case "$a" in --yes|-y) yes=true;; --force) force=true;;
    -h|--help) echo "init.sh [--yes] [--dir d] [--ref r] [--leanto-path p] [--force] [leanto init options]"
      echo "(the comments at the top of init.sh explain; leanto init --help lists its options)"; exit 0;; esac
  prev=$a
done
die() { echo "init.sh: $*" >&2; exit 1; }

# 1. elan
PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
installed=false
if ! command -v lake >/dev/null 2>&1; then
  echo "leanto needs elan, Lean's installer and version manager (like rustup or nvm)."
  echo "It installs into ~/.elan without sudo; each project's lean-toolchain picks the Lean version."
  if ! $yes; then
    printf 'Install elan now? [y/N] '
    ans=$( (read -r a </dev/tty && echo "$a") 2>/dev/null ) || ans=
    case "$ans" in y|Y|yes) ;; *) echo; die "rerun with --yes, or install elan yourself: https://lean-lang.org/install";; esac
  fi
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none
  command -v lake >/dev/null 2>&1 || die "elan installed, but lake is not on PATH"
  installed=true
fi

# 2. the smallest Lean project that can run leanto
here=$(pwd)
mkdir -p "$dir"
url=${LEANTO_GIT_URL:-https://github.com/jordw/leanto.git}
# the [[require]]'s source (leanto init writes the same text)
require_src() {
  if [ -n "$path" ]; then echo "path = \"$path\""; return; fi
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
if [ ! -f "$dir/lakefile.toml" ] || ! grep -q '^name = "leanto"' "$dir/lakefile.toml"; then
  src=$(require_src)
  printf 'name = "%s"\n\n[[require]]\nname = "leanto"\n%s\n' "$pkg" "$src" > "$dir/lakefile.toml"
fi

# 3. the rest, in Lean (the first run downloads Lean and builds leanto: a few minutes)
cd "$dir"
# leanto-init (leanto init without the backends) if this leanto has it, else
# the whole leanto
lake env true >/dev/null 2>&1 || true    # clones leanto (git), writes the manifest
lf=.lake/packages/leanto/lakefile.toml
[ -z "$path" ] || lf="$path/lakefile.toml"
if grep -q '^name = "leanto-init"' "$lf" 2>/dev/null; then init="leanto-init"; else init="leanto init"; fi
echo "init.sh: running lake exe $init in $dir/ (the first time, Lake downloads Lean $toolchain and builds leanto)"
lake exe $init --host "$here" --dir "$dir" "$@" || { s=$?
  # a leanto without `init` prints its general usage for `init --help`; one
  # with it, init's own. Only then is the version the problem.
  if [ $s = 2 ] && [ -z "$path" ] && [ "$ref" != main ] && [ "$init" != leanto-init ] \
     && ! lake exe leanto init --help 2>&1 | grep -q 'usage: leanto init'; then
    echo "init.sh: leanto $ref predates leanto init: try --ref main" >&2
  fi
  exit $s; }
# elan's installer added ~/.elan/bin to PATH in ~/.profile and the like,
# which this shell's parent has not read (the generated scripts find lake anyway)
if $installed; then
  echo
  echo "init.sh: elan is installed; to run lake yourself, open a new terminal or run . ~/.elan/env"
fi
