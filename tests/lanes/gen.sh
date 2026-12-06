# Generation of the core trees, in place (none of it is committed; bin/gen
# --list names them): the Core IR (tests/ir/Fixtures.json), Fixtures in each
# language (tests/<lang>/gen; tests/py/pyonly from Fixtures.PyOnly with py),
# and the conformance vectors, Lean's own runs (tests/vectors/<name>.json
# from tests/vectors/<Name>.lean). Every `leanto gen` and `dump-ir` of one
# module runs in one process (leanto batch: one import, one lowering), the
# modules and the vectors $LEANTO_JOBS at once.
#
# Sourced by lane build, which queues more jobs (gen_job) before calling
# gen_run; run as a script by bin/gen core:
#   bash tests/lanes/gen.sh [<lang>...]   (default: all six)
# The vectors are regenerated only when their inputs changed: the key is
# the toolchain, tests/vectors/*.lean and the hash of every .olean of
# leanto and dev/ (.lake/vectors.key). `lean --run` interprets them, and
# DeepCodecs alone takes about a minute.

# gen_job <module> <expected exit|-> <stdout file> <stderr file> <command...>:
# a line of the module's `leanto batch` file, and the exit code it must
# print (- for any: the caller looks at it)
gen_job() {
  local f; f="$S/batch/$(echo "$1" | tr . _)"
  printf '%s\t%s\t%s\n' "$3" "$4" "${*:5}" >> "$f.jobs"
  printf '%s\t%s\n' "$2" "${*:5}" >> "$f.want"
}

# gen_core <lang>...: queue the core trees of these languages
gen_core() {
  rm -rf "$S/batch"; mkdir -p "$S/batch" tests/ir
  gen_job Fixtures 0 /work/tests/ir/Fixtures.json "" dump-ir Fixtures
  local l
  for l in "$@"; do
    rm -rf "tests/$l/gen"
    gen_job Fixtures 0 "" "" gen Fixtures --to "$l" --out "/work/tests/$l/gen"
  done
  if [[ " $* " == *" py "* ]]; then
    # shapes only Python is tested on so far (Fixtures/PyOnly.lean)
    rm -rf tests/py/pyonly
    gen_job Fixtures.PyOnly 0 "" "" gen Fixtures.PyOnly --to py --out /work/tests/py/pyonly
  fi
}

vectors_key() {
  { cat lean-toolchain tests/vectors/*.lean
    find .lake/build/lib/lean dev/.lake/build/lib/lean -name '*.olean.hash' | LC_ALL=C sort | xargs cat
  } | sha256sum | cut -d' ' -f1
}

# gen_run: run the queued batches and, unless they are current, the vectors;
# fail, with each batch's errors, if an exit code is not the expected one
gen_run() {
  local key vectors=true v name
  key="$(vectors_key)"
  if [ "$(cat .lake/vectors.key 2>/dev/null)" = "$key" ]; then
    vectors=false
    for v in tests/vectors/*.lean; do
      name="$(basename "$v" .lean | tr '[:upper:]' '[:lower:]')"
      [ -s "tests/vectors/$name.json" ] || vectors=true
    done
  fi
  rm -f .lake/vectors.key
  $vectors && rm -f tests/vectors/*.json
  step "generate: leanto batch, one process per module ($(ls "$S"/batch/*.jobs | wc -l)), and the vectors ($($vectors && echo "lean --run, the slowest first" || echo "current: .lake/vectors.key"))"
  {
    ls "$S"/batch/*.jobs | sed 's/\.jobs$//; s/^/batch /'
    # the slowest first: the lane takes about as long as DeepCodecs
    if $vectors; then
      { for v in DeepCodecs Cases Raft Semantics Codecs; do echo "tests/vectors/$v.lean"; done
        ls tests/vectors/*.lean; } | awk '!seen[$0]++' | sed 's/^/vector /'
    fi
  } | xargs -P "$jobs" -L 1 bash -c '
    if [ "$0" = batch ]; then
      (cd /work/dev && lake exe leanto batch "$1.jobs") > "$1.got" 2> "$1.err" || echo "leanto batch exited $?" >> "$1.err"
    else
      name="$(basename "$1" .lean | tr "[:upper:]" "[:lower:]")"
      (cd /work/dev && lake env lean --run "/work/$1") > "tests/vectors/$name.json.tmp" ||
        { echo "lean --run $1 failed" >&2; exit 255; }
      mv "tests/vectors/$name.json.tmp" "tests/vectors/$name.json"
    fi'
  local want b failed=false
  for want in "$S"/batch/*.want; do
    b="${want%.want}"
    # batch prints one line per job, in order: <exit code>\t<command>
    if ! diff "$want" <(paste <(cut -f1 "$want") "$b.got" |
        awk -F'\t' -v OFS='\t' '{ print ($1 == "-" ? "-" : $2), $3 }') > /dev/null || [ -s "$b.err" ]; then
      echo "leanto batch $(basename "$b"): exit codes (want, got):" >&2
      diff "$want" "$b.got" >&2 || true
      cat "$b.err" >&2
      failed=true
    fi
  done
  $failed && exit 1
  $vectors && echo "$key" > .lake/vectors.key
  return 0
}

if [ "${BASH_SOURCE[0]}" = "$0" ]; then
  . tests/lanes/lib.sh
  langs=("$@"); [ ${#langs[@]} -eq 0 ] && langs=(ts rb py java go rs)
  gen_core "${langs[@]}"
  gen_run
fi
