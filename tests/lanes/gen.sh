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

# gen_core <lang>...: queue the core trees of these languages. They are
# written to $S/core first; gen_run then makes each tree in place exactly
# what leanto wrote, but leaves a file that did not change alone, so its
# time does too (cargo, for one, rebuilds what looks newer).
core_trees=()
gen_core() {
  rm -rf "$S/batch" "$S/core"; mkdir -p "$S/batch" "$S/core"
  core_trees=()
  gen_job Fixtures 0 "$S/core/Fixtures.json" "" dump-ir Fixtures
  local l
  for l in "$@"; do
    core_trees+=("tests/$l/gen")
    # Rust's test and host code is generated against `&`-borrowed read-only
    # parameters (--borrow-params, leanto's opt-in); a host that does not
    # pass the flag gets the default by-value ABI (pinned in tests/lanes/rs.sh)
    if [ "$l" = rs ]; then rs_opts=--borrow-params; else rs_opts=; fi
    gen_job Fixtures 0 "" "" gen Fixtures --to "$l" --out "$S/core/tests/$l/gen" $rs_opts
    if [ "$l" = ts ]; then
      # the API JSON codecs (--json api, docs/proposals/api-json.md) of the fixture types that
      # have every API kind of field (Fixtures/ApiJson.lean), in their own tree
      core_trees+=("tests/ts/apigen")
      # (leanto's gen takes --out straight after --to, so --json api follows it)
      gen_job Fixtures.ApiJson 0 "" "" gen Fixtures.ApiJson --to ts --out "$S/core/tests/ts/apigen" --json api
    fi
    if [ "$l" = rb ]; then
      core_trees+=("tests/rb/apigen")
      gen_job Fixtures.ApiJson 0 "" "" gen Fixtures.ApiJson --to rb --out "$S/core/tests/rb/apigen" --json api
    fi
    if [ "$l" = py ]; then
      core_trees+=("tests/py/apigen")
      gen_job Fixtures.ApiJson 0 "" "" gen Fixtures.ApiJson --to py --out "$S/core/tests/py/apigen" --json api
    fi
    if [ "$l" = java ]; then
      # its own package tree (--package apigen: apigen.fixtures.apijson and apigen.leanto.rt, beside
      # the canonical tree's fixtures and leanto.rt on one classpath)
      core_trees+=("tests/java/apigen")
      gen_job Fixtures.ApiJson 0 "" "" gen Fixtures.ApiJson --to java --out "$S/core/tests/java/apigen" --json api --package apigen
    fi
    if [ "$l" = rs ]; then
      # its own crate (fixtures_api_json, a workspace member of tests/rs): the API
      # JSON codecs, by value like the canonical tree (no --borrow-params)
      core_trees+=("tests/rs/apigen")
      gen_job Fixtures.ApiJson 0 "" "" gen Fixtures.ApiJson --to rs --out "$S/core/tests/rs/apigen" --json api
    fi
    if [ "$l" = go ]; then
      # its own package tree in the tests/go module: --no-go-mod (no nested go.mod, so go vet,
      # gofmt and staticcheck over ./... cover it), the packages at leanto.test/apigen
      core_trees+=("tests/go/apigen")
      gen_job Fixtures.ApiJson 0 "" "" gen Fixtures.ApiJson --to go --out "$S/core/tests/go/apigen" --json api --module leanto.test/apigen --no-go-mod
    fi
  done
  if [[ " $* " == *" py "* ]]; then
    # shapes only Python is tested on so far (Fixtures/PyOnly.lean)
    core_trees+=(tests/py/pyonly)
    gen_job Fixtures.PyOnly 0 "" "" gen Fixtures.PyOnly --to py --out "$S/core/tests/py/pyonly"
  fi
}

# sync_tree <from> <to>: <to> holds exactly <from>'s files afterwards; a
# file whose contents did not change is not touched
# Every step checks its own status and sync_tree returns non-zero if any
# failed: gen_run calls it as `sync_tree … || failed=true`, and a function
# run in a context that ignores `set -e` loses automatic failure there,
# so an unchecked `cp` failing halfway used to be silently ignored (the
# tree lanes then read a stale or half-written tree).
sync_tree() {
  local f list rc=0
  [ -d "$1" ] || { echo "sync_tree: $1: no such directory (produced by the leanto batch gen job with --out $1)" >&2; return 1; }
  mkdir -p "$2" || { echo "sync_tree: cannot create $2" >&2; return 1; }
  list="$(mktemp)" || { echo "sync_tree: mktemp failed" >&2; return 1; }
  (cd "$2" && find . -type f -print0) > "$list" \
    || { echo "sync_tree: cannot list $2" >&2; rm -f "$list"; return 1; }
  while IFS= read -r -d '' f; do
    if [ ! -f "$1/$f" ]; then
      rm -f "$2/$f" || { echo "sync_tree: cannot remove stale $2/$f" >&2; rc=1; }
    fi
  done < "$list"
  find "$2" -depth -mindepth 1 -type d -empty -delete \
    || { echo "sync_tree: cannot prune empty directories in $2" >&2; rc=1; }
  (cd "$1" && find . -type f -print0) > "$list" \
    || { echo "sync_tree: cannot list $1" >&2; rm -f "$list"; return 1; }
  while IFS= read -r -d '' f; do
    if ! cmp -s "$1/$f" "$2/$f"; then
      mkdir -p "$(dirname "$2/$f")" \
        || { echo "sync_tree: cannot create $(dirname "$2/$f")" >&2; rc=1; continue; }
      # copied under a temporary name, then renamed: a reader sees the old file or the new
      # one (a leftover .sync-tmp from an interrupted run is removed by the first loop)
      cp "$1/$f" "$2/$f.sync-tmp" && mv -f "$2/$f.sync-tmp" "$2/$f" \
        || { echo "sync_tree: cannot copy $1/$f to $2/$f" >&2; rc=1; }
    fi
  done < "$list"
  rm -f "$list" || rc=1
  return $rc
}

vectors_key() {
  { cat lean-toolchain tests/vectors/*.lean
    find .lake/build/lib/lean dev/.lake/build/lib/lean -name '*.olean.hash' | LC_ALL=C sort | xargs cat
  } | sha256sum | cut -d' ' -f1
}

# gen_run: run the queued batches and, unless they are current, the vectors;
# fail, with each batch's errors, if an exit code is not the expected one.
# The printed exit codes are not trusted alone: a job that reports 0 but
# writes no --out tree or stdout file fails here, naming the job, instead
# of passing the build lane and surfacing in the lane that reads the tree
# (the java lane's `find: .../gen/javatv: No such file or directory`).
# The xargs status is captured explicitly too: it is the only signal a
# vector crash (or a killed batch wrapper) gives, and relying on
# pipefail/set -e to honour it breaks the moment gen_run runs in a context
# that suppresses -e (tests/genrun/run.sh pins all of this).
gen_run() {
  local key vectors=true v name pipe_failed=false
  key="$(vectors_key)"
  if [ "$(cat .lake/vectors.key 2>/dev/null)" = "$key" ]; then
    vectors=false
    for v in tests/vectors/*.lean; do
      name="$(basename "$v" .lean | tr '[:upper:]' '[:lower:]')"
      [ -s "tests/vectors/$name.json" ] || vectors=true
    done
  fi
  # The key goes first, so an interrupted run regenerates next time. The JSON is
  # NOT removed here: a lane reading a vector sees the old file or the new one,
  # never a missing or half-written one (each vector is written to a .tmp file
  # and renamed over the old one below; stale vectors are removed at the end).
  if $vectors; then rm -f .lake/vectors.key tests/vectors/*.json.tmp; fi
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
        { rm -f "tests/vectors/$name.json.tmp"; echo "lean --run $1 failed" >&2; exit 255; }
      mv "tests/vectors/$name.json.tmp" "tests/vectors/$name.json"
    fi' || pipe_failed=true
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
  # the batches print one exit code per job (checked above); verify the
  # outputs those jobs were queued to produce, pairing .want with .jobs by
  # line (an empty field is emitted as -: tab is IFS whitespace, so an
  # empty field would shift the rest of the line in `read`)
  local bname exp of ef cmd out
  for want in "$S"/batch/*.want; do
    b="${want%.want}"; bname="$(basename "$b")"
    while IFS=$'\t' read -r exp of ef cmd; do
      [ -n "$cmd" ] || continue
      if [ "$exp" = 0 ] && [ "$of" != - ] && [ ! -s "$of" ]; then
        echo "generate: job produced no stdout file: $cmd (batch $bname; expected $of)" >&2; failed=true
      fi
      if [ "$exp" = 0 ]; then
        out="$(printf '%s' "$cmd" | awk '{ for (i = 1; i <= NF; i++) if ($i == "--out") print $(i + 1) }')"
        if [ -n "$out" ] && { [ ! -d "$out" ] || [ -z "$(find "$out" -type f -print -quit 2>/dev/null)" ]; }; then
          echo "generate: job produced no output tree: $cmd (batch $bname; expected files under $out)" >&2; failed=true
        fi
      fi
      if [ "$ef" != - ] && [ ! -f "$ef" ]; then
        echo "generate: job's stderr file was never created: $cmd (batch $bname; expected $ef)" >&2; failed=true
      fi
    done < <(awk -F'\t' -v OFS='\t' 'FNR==NR { e[FNR] = $1; next } { print e[FNR], ($1 == "" ? "-" : $1), ($2 == "" ? "-" : $2), $3 }' "$b.want" "$b.jobs")
  done
  if $vectors; then
    for v in tests/vectors/*.lean; do
      name="$(basename "$v" .lean | tr '[:upper:]' '[:lower:]')"
      if [ ! -s "tests/vectors/$name.json" ]; then
        echo "generate: vector produced no output: lean --run $v (expected tests/vectors/$name.json)" >&2; failed=true
      fi
    done
  fi
  if $pipe_failed; then
    echo "generate: xargs reported a failed job (a vector crash or a killed batch wrapper; see above)" >&2
    failed=true
  fi
  if $failed; then echo "generate: FAILED (jobs named above)" >&2; exit 1; fi
  local t
  for t in "${core_trees[@]}"; do sync_tree "$S/core/$t" "$t" || failed=true; done
  if $failed; then echo "generate: FAILED (jobs named above)" >&2; exit 1; fi
  mkdir -p tests/ir
  [ -s "$S/core/Fixtures.json" ] || { echo "generate: job produced no stdout file: dump-ir Fixtures (expected $S/core/Fixtures.json)" >&2; exit 1; }
  # renamed into place, so a reader sees the old file or the new one
  cmp -s "$S/core/Fixtures.json" tests/ir/Fixtures.json ||
    { cp "$S/core/Fixtures.json" tests/ir/.Fixtures.json.tmp && mv -f tests/ir/.Fixtures.json.tmp tests/ir/Fixtures.json; } ||
    { echo "generate: cannot write tests/ir/Fixtures.json" >&2; exit 1; }
  if $vectors; then
    # a vector whose .lean is gone is stale: remove it now that the new ones are in place
    keep=" $(for v in tests/vectors/*.lean; do basename "$v" .lean | tr '[:upper:]' '[:lower:]'; done | tr '\n' ' ') "
    for j in tests/vectors/*.json; do
      [ -e "$j" ] || continue
      case "$keep" in *" $(basename "$j" .json) "*) ;; *) rm -f "$j" ;; esac
    done
  fi
  $vectors && echo "$key" > .lake/vectors.key
  return 0
}

if [ "${BASH_SOURCE[0]}" = "$0" ]; then
  . tests/lanes/lib.sh
  langs=("$@"); [ ${#langs[@]} -eq 0 ] && langs=(ts rb py java go rs)
  gen_core "${langs[@]}"
  gen_run
fi
