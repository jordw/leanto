# Lane init: init.sh and `leanto init` in fresh TypeScript, Ruby, Python, Java
# and Go host projects (in the scratch directory): build, gen, check, run the
# output, idempotence (tests/init/run.sh, in two halves); --leanto-path; the
# agent workflow; an existing 0.7 host; the managed Lean bootstrap; the npm
# launcher; the first-run journey. (Upgrading a previous release is lane
# upgrade.) The suites are independent (each in its own scratch directory)
# and run side by side, the longest first, LEANTO_INIT_JOBS at a time
# (default: a quarter of the cores,
# at least 4); each one's output is printed whole when it ends, so the log
# reads suite by suite.
. tests/lanes/lib.sh
suites="run-a:run.sh:a run-b:run.sh:b workflow:workflow.sh first-run:first-run.sh
  bootstrap:bootstrap.sh npm:npm.sh path:path.sh existing:existing.sh nested:nested.sh:
  smoke-py:smoke-py.sh: smoke-ts:smoke-ts.sh: no-package:no-package.sh: two-langs:two-langs.sh: smoke-go:smoke-go.sh: machines-discovery:machines-discovery.sh:
  two-models:two-models.sh: commands-rb:host-commands.sh:rb commands-ts:host-commands.sh:ts"
max="${LEANTO_INIT_JOBS:-$((jobs / 4 > 4 ? jobs / 4 : 4))}"
# every host generates the same starter module: one gen cache for all of them
# (the key holds everything a gen reads, so a hit is that gen's own output)
export LEANTO_GEN_CACHE_DIR="$S/gen-cache"
one() { # one <name> <script> [arg]: run a suite, print its log, keep its status
  local name="$1" script="$2" st=0
  sh "tests/init/$script" "$S/init-$name" ${3:+"$3"} > "$S/init-$name.log" 2>&1 || st=$?
  { step "init: $name (tests/init/$script${3:+ $3}): $([ $st = 0 ] && echo passed || echo "FAILED, exit $st")"
    cat "$S/init-$name.log"; } > "$S/init-$name.out"
  cat "$S/init-$name.out"
  echo $st > "$S/init-$name.status"
}
step "init: $(echo $suites | wc -w) suites, $max at a time"
for s in $suites; do
  IFS=: read -r name script arg <<< "$s"
  while [ "$(jobs -rp | wc -l)" -ge "$max" ]; do wait -n || true; done
  one "$name" "$script" "$arg" &
done
wait
failed=""
for s in $suites; do
  name="${s%%:*}"
  [ "$(cat "$S/init-$name.status" 2>/dev/null)" = 0 ] || failed="$failed $name"
done
[ -z "$failed" ] || { echo "init: failed:$failed (each one's log is above, under its name)" >&2; exit 1; }
echo "init: every suite passed"
