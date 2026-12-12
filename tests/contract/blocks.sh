#!/bin/sh
# The contract blocks of generated code, as plain text (tests/contract/):
#   sh tests/contract/blocks.sh <trees> <out>
# <trees>/<lang> is what `leanto gen <Module> --to <lang> --proofs ...` wrote;
# <out>/<Module>.<lang>.txt lists, per public function, its Lean name and
# the block with the comment syntax and indentation removed, whatever the
# language (TypeScript and Java `/** * */`, Python docstrings, Ruby `#`, Go
# `//` and Rust `///`). The blocks are one text in every language
# (tests/contract/run.sh checks that), so these files differ only in the
# functions each language's file names. Nothing in a snapshot is typed by hand.
set -eu
trees="${1:?usage: sh tests/contract/blocks.sh <trees> <out>}"
out="${2:?usage: sh tests/contract/blocks.sh <trees> <out>}"
module="${3:-Fixtures.Contract}"
mkdir -p "$out"
for t in "$trees"/*; do
  lang="$(basename "$t")"
  # every line of a block is a comment line: its marker, or (Python) inside the docstring
  case "$lang" in
    ts|java) mark='*' ;; rb) mark='#' ;; go) mark='//' ;; rs) mark='///' ;; *) mark='' ;;
  esac
  find "$t" -type f \( -name '*.ts' -o -name '*.rb' -o -name '*.py' -o -name '*.java' -o -name '*.go' -o -name '*.rs' \) \
    | LC_ALL=C sort | while read -r f; do cat "$f"; done \
    | awk -v mark="$mark" -v lang="$lang" '
      function strip(l) {
        sub(/^[ \t]*/, "", l)
        sub(/^("""|\/\*\*|\/\/\/|\/\/|#|\*)/, "", l)
        sub(/^[ \t]*/, "", l)
        return l
      }
      { s = strip($0); raw = $0; sub(/^[ \t]*/, "", raw) }
      inblock && mark != "" && index(raw, mark) != 1 {
        print "contract block (" lang "): a line outside the comment: " $0 > "/dev/stderr"; exit 1
      }
      s ~ /Lean: `|Lean.s `/ {
        n = s; sub(/^[^`]*`/, "", n); sub(/`.*$/, "", n); name = n
      }
      s == "Contract:" { inblock = 1; print "== " name }
      inblock && s != "" { print s }
      inblock && s ~ /^translation: / { inblock = 0 }
    ' > "$out/$module.$lang.txt"
done
# (a pipeline's status is its last command's: the awk check above fails the script)
