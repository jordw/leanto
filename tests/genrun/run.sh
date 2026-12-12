#!/usr/bin/env bash
# gen_run (tests/lanes/gen.sh) must fail loudly, naming the job, when a
# generation job fails or produces nothing: a batch that prints exit 0 but
# writes no --out tree, a batch process killed outright (OOM on a small
# machine), a job whose own exit code is wrong, or a vector that crashes.
# Before this test, the first of those passed the build lane and surfaced
# later, in the java lane, as `find: .../gen/javatv: No such file or
# directory`. The lane helpers need_dir/need_file (tests/lanes/lib.sh) are
# checked too: a lane reading build-lane output must name its producer
# instead of failing cryptically on a missing tree.
#
# Run in the dev container (the build lane runs it):
#   bin/dev bash tests/genrun/run.sh
# A fake `lake` first in PATH plays leanto batch / lean --run per case
# (GENRUN_FAKE_MODE); the real gen_run runs. tests/vectors/*.json,
# tests/ir/Fixtures.json and .lake/vectors.key are backed up and restored,
# because a forced vector run rewrites them.
set -uo pipefail
cd /work
T="$(mktemp -d /tmp/leanto-genrun.XXXXXX)"
backup="$T/backup"; mkdir -p "$backup/vectors" "$backup/ir" "$T/fakebin"
had_key=0; [ -f .lake/vectors.key ] && { cp .lake/vectors.key "$backup/"; had_key=1; }
for f in tests/vectors/*.json; do [ -e "$f" ] && cp "$f" "$backup/vectors/"; done
had_ir=0; [ -f tests/ir/Fixtures.json ] && { cp tests/ir/Fixtures.json "$backup/ir/"; had_ir=1; }
restore() {
  rm -f tests/vectors/*.json tests/vectors/*.json.tmp
  for f in "$backup"/vectors/*.json; do [ -e "$f" ] && cp "$f" tests/vectors/; done
  if [ "$had_key" = 1 ]; then cp "$backup/vectors.key" .lake/vectors.key; else rm -f .lake/vectors.key; fi
  if [ "$had_ir" = 1 ]; then cp "$backup/ir/Fixtures.json" tests/ir/Fixtures.json; else rm -f tests/ir/Fixtures.json; fi
  if [ -z "${GENRUN_KEEP:-}" ]; then rm -rf "$T"; else echo "genrun: kept $T" >&2; fi
}
trap restore EXIT

# The fake lake: `lake exe leanto batch <jobs>` plays one batch file the way
# real leanto batch does (create each job's stdout/stderr file first, then
# print "<code>\t<cmd>" per job), with GENRUN_FAKE_MODE choosing the failure:
#   ok       gen writes its --out tree, dump-ir its stdout file; a job whose
#            command names Fixtures.Unsupported fails with code 1 and its
#            error in the stderr file (as the real one does)
#   silent   every job prints code 0 and exits 0, but gen writes no tree and
#            dump-ir an empty stdout file (the hole this test pins)
#   genfail  every job prints code 1
#   oom      the batch process is killed before printing anything (exit 137)
# `lake env lean --run <file>` prints a dummy vector, or crashes (255) for
# the file named by GENRUN_FAKE_CRASH_VECTOR.
cat > "$T/fakebin/lake" <<'PYEOF'
#!/usr/bin/env python
import os, pathlib, sys
mode = os.environ.get("GENRUN_FAKE_MODE", "ok")
args = sys.argv[1:]
def touch(p):
    fp = pathlib.Path(p); fp.parent.mkdir(parents=True, exist_ok=True); fp.write_text("")
if args[:3] == ["exe", "leanto", "batch"]:
    if mode == "oom":
        print("Killed", file=sys.stderr); sys.exit(137)
    for line in pathlib.Path(args[3]).read_text().splitlines():
        if not line.strip():
            continue
        parts = (line.split("\t") + ["", "", ""])[:3]
        of, ef, cmd = parts
        if of: touch(of)
        if ef: touch(ef)
        if "Unsupported" in cmd:
            if ef: pathlib.Path(ef).write_text("error: fake failure\n")
            print(f"1\t{cmd}"); continue
        if mode == "silent":
            print(f"0\t{cmd}"); continue
        if mode == "genfail":
            if ef: pathlib.Path(ef).write_text("error: fake failure\n")
            print(f"1\t{cmd}"); continue
        words = cmd.split(" ")
        if "--out" in words:
            out = pathlib.Path(words[words.index("--out") + 1])
            out.mkdir(parents=True, exist_ok=True)
            (out / "Fake.java").write_text("// fake generated\n")
            if of: pathlib.Path(of).write_text(f"wrote {out}/Fake.java\n")
        elif words[0] == "dump-ir":
            ir = pathlib.Path("/work/tests/ir/Fixtures.json")
            if of: pathlib.Path(of).write_text(ir.read_text() if ir.exists() else "{}\n")
        print(f"0\t{cmd}")
    sys.exit(0)
if args[:2] == ["env", "lean"] and "--run" in args:
    f = args[args.index("--run") + 1]
    log = os.environ.get("GENRUN_MISSING_LOG", "")
    if log:
        # every vector with a .lean must have its .json here, at every call
        vdir = pathlib.Path("/work/tests/vectors")
        absent = [p.name for p in sorted(vdir.glob("*.lean"))
                  if not (vdir / (p.stem.lower() + ".json")).exists()]
        if absent:
            with open(log, "a") as fh: fh.write(" ".join(absent) + "\n")
    if os.environ.get("GENRUN_FAKE_CRASH_VECTOR", "") == os.path.basename(f):
        print("fake lean crash", file=sys.stderr); sys.exit(255)
    print("{}"); sys.exit(0)
print(f"fake lake: unexpected arguments {args}", file=sys.stderr); sys.exit(99)
PYEOF
chmod +x "$T/fakebin/lake"

fails=0
ok() { echo "ok: $1"; }
bad() { echo "FAIL: $1 (log: $2)"; fails=$((fails + 1)); }

# run_case <name> <mode> <jobs> [crash-vector]: queue the same three jobs the
# build lane queues around the java tree (a --out gen, a dump-ir with a
# stdout file, an expected-failure dump-ir), run the real gen_run in a
# subshell with -e off (gen_run exits 1 itself on failure, as the lane
# wants), and print its exit status. The log is $T/<name>.log.
run_case() {
  local name="$1" mode="$2" njobs="$3" crash="${4:-}"
  local case_dir="$T/case-$name" log="$T/$name.log"
  mkdir -p "$case_dir/batch" "$case_dir/core" "$case_dir/errors"
  GENRUN_FAKE_MODE="$mode" GENRUN_FAKE_CRASH_VECTOR="$crash" \
  LEANTO_SCRATCH="$case_dir" PATH="$T/fakebin:$PATH" \
  bash -c '
    . tests/lanes/lib.sh
    set +e
    . tests/lanes/gen.sh
    core_trees=()
    jobs="$1"
    gen_job Fixtures.JavaTypeVars 0 "" "" gen Fixtures.JavaTypeVars --to java --out "$S/gen/javatv"
    gen_job Fixtures 0 "$S/core/Fixtures.json" "" dump-ir Fixtures
    gen_job Fixtures.Unsupported 1 "" "$S/errors/Unsupported.txt" dump-ir Fixtures.Unsupported
    gen_run
  ' _ "$njobs" > "$log" 2>&1
  echo $?
}

st="$(run_case ok ok 2)"
if [ "$st" = 0 ] && [ -f "$T/case-ok/gen/javatv/Fake.java" ] \
   && [ -s "$T/case-ok/core/Fixtures.json" ] && [ -s "$T/case-ok/errors/Unsupported.txt" ]; then
  ok "ok: a clean run passes and writes the --out tree, the dump-ir file and the error file"
else bad "ok: a clean run should pass (status $st)" "$T/ok.log"; fi

st="$(run_case silent silent 2)"
if [ "$st" != 0 ] && grep -q "gen Fixtures.JavaTypeVars --to java" "$T/silent.log"; then
  ok "silent: exit 0 with no --out tree fails gen_run, naming the job"
else bad "silent: exit 0 with no --out tree must fail gen_run naming the job (status $st)" "$T/silent.log"; fi

st="$(run_case oom oom 2)"
if [ "$st" != 0 ] && grep -q "Fixtures_JavaTypeVars" "$T/oom.log"; then
  ok "oom: a killed batch process fails gen_run, naming the batch"
else bad "oom: a killed batch must fail gen_run naming the batch (status $st)" "$T/oom.log"; fi

st="$(run_case genfail genfail 2)"
if [ "$st" != 0 ] && grep -q "Fixtures_JavaTypeVars" "$T/genfail.log"; then
  ok "genfail: a job printing exit 1 fails gen_run, naming the batch"
else bad "genfail: a job printing exit 1 must fail gen_run (status $st)" "$T/genfail.log"; fi

# A crashing vector: force the vectors to rerun (the backup is restored on
# exit), one job at a time so the batches finish first and only the vector
# failure can fail the run.
rm -f .lake/vectors.key
st="$(run_case vectorcrash ok 1 Cases.lean)"
if [ "$st" != 0 ] && grep -q "Cases.lean" "$T/vectorcrash.log"; then
  ok "vectorcrash: a crashing lean --run fails gen_run, naming the vector"
else bad "vectorcrash: a crashing vector must fail gen_run naming it (status $st)" "$T/vectorcrash.log"; fi

# A regeneration of the vectors never leaves one missing: the old files stay
# until each is renamed over, a vector whose .lean is gone is removed at the
# end, and the fake lean --run logs (GENRUN_MISSING_LOG) every call at which a
# vector that has a .lean is absent. Lanes read the vectors, so this is what
# a lane running during a rewrite could see.
rm -f .lake/vectors.key "$T/vector-missing.log"
for v in tests/vectors/*.lean; do
  echo old > "tests/vectors/$(basename "$v" .lean | tr '[:upper:]' '[:lower:]').json"
done
echo old > tests/vectors/genrun-gone.json
export GENRUN_MISSING_LOG="$T/vector-missing.log"
st="$(run_case vectorfresh ok 2)"
unset GENRUN_MISSING_LOG
if [ "$st" = 0 ] && [ ! -e "$T/vector-missing.log" ] && [ ! -e tests/vectors/genrun-gone.json ] \
   && [ -z "$(grep -lx old tests/vectors/*.json)" ] && [ -n "$(ls tests/vectors/*.json)" ]; then
  ok "vectorfresh: a regeneration never has a vector missing, removes the stale one and rewrites every vector"
else
  bad "vectorfresh: vectors must stay present through a regeneration (status $st; missing: $(cat "$T/vector-missing.log" 2>/dev/null))" "$T/vectorfresh.log"
fi

# need_dir/need_file name the producer of a missing input.
need_log="$T/need.log"
( export LEANTO_SCRATCH="$T/need-scratch"; . tests/lanes/lib.sh; set +e
  need_dir "$T/no-such-dir" "the test producer"
  need_file "$T/no-such-file" "the test producer" ) > "$need_log" 2>&1
nst=$?
if [ "$nst" != 0 ] && grep -q "no-such-dir" "$need_log" && grep -q "no-such-file" "$need_log" \
   && [ "$(grep -c 'the test producer' "$need_log")" = 2 ]; then
  ok "need: need_dir/need_file fail naming the path and its producer"
else bad "need: need_dir/need_file must fail naming path and producer (status $nst)" "$need_log"; fi

# sync_tree (tests/lanes/gen.sh), called as gen_run calls it
# (`sync_tree … || failed=true`, which suppresses `set -e` inside the
# function): a copy that cannot be made must still fail the sync, and a
# clean sync removes stale files and copies new ones.
sync_log="$T/sync.log"
(
  set -e
  . tests/lanes/gen.sh
  src="$T/sync-src"; dst="$T/sync-dst"
  mkdir -p "$src/sub" "$dst/sub"
  printf 'new\n' > "$src/sub/Fake.java"
  printf 'stale\n' > "$dst/stale.txt"
  printf 'old\n' > "$dst/sub/Fake.java"
  failed=false
  sync_tree "$src" "$dst" || failed=true
  [ "$failed" = false ] && [ ! -e "$dst/stale.txt" ] \
    && [ "$(cat "$dst/sub/Fake.java")" = new ] \
    || { echo "sync_tree: clean sync misbehaved (failed=$failed)" >&2; exit 1; }
  # a destination path blocked by a symlink to a regular file: creating
  # the directory and copying the file must both fail, and sync_tree
  # must say so via its exit status even under `|| failed=true`
  mkdir -p "$src/blocker"
  printf 'blocked\n' > "$src/blocker/Fake.java"
  printf 'target\n' > "$T/blocker-target"
  ln -s "$T/blocker-target" "$dst/blocker"
  failed=false
  sync_tree "$src" "$dst" || failed=true
  [ "$failed" = true ] \
    || { echo "sync_tree: a blocked copy was silently ignored" >&2; exit 1; }
) > "$sync_log" 2>&1
sst=$?
if [ "$sst" = 0 ] && grep -q "sync_tree:" "$sync_log"; then
  ok "sync_tree: a clean sync passes; a blocked copy fails it (named) even under '|| failed=true'"
else bad "sync_tree: clean sync or blocked-copy case misbehaved (status $sst)" "$sync_log"; fi

if [ "$fails" = 0 ]; then echo "genrun: all cases passed"; else echo "genrun: $fails case(s) failed"; exit 1; fi
