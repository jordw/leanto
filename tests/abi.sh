#!/bin/sh
# The public API that generated code shows host code, per Lean module and
# language: the snapshots in tests/abi/ (CONTRIBUTING.md, "The public API
# snapshot"); tests/lanes/build.sh generates the trees and compares.
#   sh tests/abi.sh <trees> <out>
# <trees>/<Module>/<lang> is what `leanto gen <Module> --to <lang>` wrote, and
# <trees>/<Module>/rs-borrow the same for Rust with --borrow-params. Writes
# <out>/<Module>.<lang>.txt for each, <lang> being ts rb py java go rs or
# rs-borrow.
#
# A module's files in a language are the generated files of its own directory
# (ts Examples/, rb sig/examples/, py examples/, java examples/, go
# examples/*/, rs src/examples/) whose header names the module, so its codec
# file comes too. The runtime and the Lean helper modules (Lean, lean) are not
# the module's API and are left out. Each file's declarations come from a tool
# of its language where one prints them exactly:
#   ts        tsc --declaration (the .d.ts of the module's files)
#   java      javac -Xprint (the public members, without comments)
#   rb        the RBS signatures the generator writes (sig/examples/*.rbs), and
#             the parameter names from Ruby's Method#parameters (RBS has none)
# and from the small printers in tests/abi-print/ elsewhere: py (the syntax
# tree: __all__, public names, signatures, annotated fields), go (go/parser: the
# exported declarations), rs (rs.awk: pub items, pub struct/enum bodies, impl
# pub fns). A module with no file in a language is an error.
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
trees="${1:?usage: sh tests/abi.sh <trees> <out>}"
out="${2:?usage: sh tests/abi.sh <trees> <out>}"
scratch="$(mktemp -d -t leanto-abi.XXXXXX)"
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$out"

# module_files <tree> <lang dir> <Module>: the module's own generated files,
# sorted, one per line (fails when there are none)
module_files() {
  case "$2" in
    ts) pat="$1/Examples/*.ts" ;;
    rb) pat="$1/sig/examples/*.rbs" ;;
    py) pat="$1/examples/*.py" ;;
    java) pat="$1/examples/*.java" ;;
    go) pat="$1/examples/*/*.go" ;;
    rs|rs-borrow) pat="$1/src/examples/*.rs" ;;
  esac
  found=""
  for f in $pat; do
    [ -f "$f" ] || continue
    if grep -qF -e "from \`$3\`" -e "from $3." "$f"; then found="$found$f
"
    fi
  done
  if [ -z "$found" ]; then
    echo "tests/abi.sh: no generated $2 file of $3 in $1 (its header names the module)" >&2
    exit 1
  fi
  printf '%s' "$found" | sort
}

# ts_decls <tree> <file>...: the declarations of the files, as tsc emits them
ts_decls() {
  tree="$1"; shift
  rm -rf "$scratch/tsd"
  # --removeComments: the docstrings cite Lean's line numbers, which would
  # make the snapshot change with every edit above a declaration
  tsc --declaration --emitDeclarationOnly --removeComments --outDir "$scratch/tsd" --rootDir "$tree" \
    --module nodenext --moduleResolution nodenext --target es2022 --strict \
    --allowImportingTsExtensions "$@"
  for f in "$@"; do
    rel="${f#"$tree"/}"
    cat "$scratch/tsd/${rel%.ts}.d.ts"
  done
}

# java_decls <tree> <file>...: javac's declarations, without comments and
# private members (javac -Xprint prints every member)
java_decls() {
  tree="$1"; shift
  for f in "$@"; do
    javac -Xprint -sourcepath "$tree" "$f" > "$scratch/javac.out" 2> "$scratch/javac.err" ||
      { cat "$scratch/javac.err" >&2; exit 1; }
    # javac wraps a long declaration onto continuation lines: a declaration
    # ends with `;`, `{` or `}`, so the lines before that are joined to it
    awk '
      function flush() { if (buf != "") { if (buf !~ /^[ \t]*private /) print buf; buf = "" } }
      /\/\*\*/ { incomment = 1 }
      incomment { if ($0 ~ /\*\//) incomment = 0; next }
      /^[ \t]*$/ { flush(); next }
      { sub(/^[ \t]+/, ""); buf = (buf == "" ? $0 : buf " " $0) }
      /[;{}][ \t]*$/ { flush() }
      END { flush() }' "$scratch/javac.out"
  done
}

# rb_decls <tree> <Module> <file>...: the RBS signatures, then the module's
# public singleton methods with their parameters' kinds and names: RBS carries
# no parameter names, and Ruby's own Method#parameters reads them from the
# loaded module
rb_decls() {
  tree="$1"; mod="$2"; shift 2
  cat "$@"
  echo "# Method#parameters, from the loaded module:"
  for f in "$@"; do
    rel="${f#"$tree"/sig/}"
    ruby -I "$tree" -e '
      require ARGV[0]
      mod = Object.const_get(ARGV[1])
      mod.singleton_methods(false).sort.each do |name|
        params = mod.method(name).parameters.map { |kind, pname| "#{kind} #{pname}" }
        puts "#{name}(#{params.join(", ")})"
      end' "${rel%.rbs}" "$(echo "$mod" | sed 's/\./::/g')"
  done
}

# print_module <tree> <lang dir> <Module>: the declarations of the module in
# that language, to stdout
print_module() {
  files="$(module_files "$1" "$2" "$3")"
  set -- "$1" "$2" "$3" $files
  tree="$1"; lang="$2"; mod="$3"; shift 3
  case "$lang" in
    ts) ts_decls "$tree" "$@" ;;
    rb) rb_decls "$tree" "$mod" "$@" ;;
    py) for f in "$@"; do python "$here/abi-print/py.py" "$f"; done ;;
    java) java_decls "$tree" "$@" ;;
    go) [ -x "$scratch/abi-go" ] || go build -o "$scratch/abi-go" "$here/abi-print/go.go"
        for f in "$@"; do "$scratch/abi-go" "$f"; done ;;
    rs|rs-borrow) for f in "$@"; do awk -f "$here/abi-print/rs.awk" "$f"; done ;;
  esac
}

count=0
for mdir in "$trees"/*/; do
  m="$(basename "$mdir")"
  for ldir in "$mdir"*/; do
    [ -d "$ldir" ] || continue
    l="$(basename "$ldir")"
    case "$l" in ts|rb|py|java|go|rs|rs-borrow) ;; *) echo "tests/abi.sh: $ldir is not a language tree" >&2; exit 1 ;; esac
    print_module "$ldir" "$l" "$m" > "$out/$m.$l.txt"
    count=$((count + 1))
  done
done
[ "$count" -gt 0 ] || { echo "tests/abi.sh: no trees in $trees" >&2; exit 1; }
echo "tests/abi.sh: $count snapshots in $out"
