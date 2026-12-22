# Sourced by every lane (tests/lanes/<lane>.sh), which tests/lanes/run.sh runs
# inside the dev container from the repository root (/work). The environment:
#   LEANTO_SCRATCH  the run's scratch directory (outside the repository:
#                   bin/test makes it with mktemp and removes it on exit);
#                   build generates the core trees in place (bin/gen --list)
#                   and a few lanes' extra trees here ($S/gen), and the other
#                   lanes read them
#   LEANTO_UPDATE   1: rewrite snapshots instead of comparing (bin/test --update)
#   LEANTO_FULL     1: the slow extras too (bin/test --full)
#   LEANTO_LANES    the lanes of this run (build generates only what they need)
#   LEANTO_JOBS     how many processes a lane may run at once
#   LEANTO_BUILD_CHECKS  0: build only builds, and keeps the samples if the kernel
#                   has checked these very ones (CI's lane jobs: the build job did)
#   LEANTO_GEN_ALL  1: build generates every language (every lane runs)
set -euo pipefail
cd /work
export S="${LEANTO_SCRATCH:?run lanes through bin/test}"   # the steps' commands use it
update=false; [ "${LEANTO_UPDATE:-}" = 1 ] && update=true
full=false; [ "${LEANTO_FULL:-}" = 1 ] && full=true
jobs="${LEANTO_JOBS:-$(nproc)}"

# a step of a lane, as it appears in the lane's log
step() { echo "== [${SECONDS}s] $*"; }
# leanto in the dev package (dev/lakefile.toml), where Examples, Fixtures,
# Specs and Proofs are built; paths given to it are absolute
leanto() { (cd /work/dev && lake exe leanto "$@"); }
# lake build in dev/, under a lock: the lanes run side by side in one
# checkout and tests/machine/*.sh each build their own modules there, so
# two lanes must not build in dev/.lake at once (the apps/site lanes flock
# apps/billing's workspace the same way). Lane build has already built
# every module, so this is a no-op check once it has run; the lock only
# serializes that check (and any real rebuild).
dev_build() { flock /work/.lake/dev-build.lock sh -c 'cd /work/dev && lake build -q "$@"' sh "$@"; }
# side_by_side: run independent steps at once, the first ones first, each a
# line `<what it checks> | <command>` on stdin. A step's output is printed
# whole when it ends; the failed ones' come last, where tests/lanes/run.sh
# looks. All lanes of a run share one limit, LEANTO_STEPS: by default one per
# core and per 4 GB of memory (the container's cap, if it has one). A step
# holds its place by a lock that ends with it, so a step must not call
# side_by_side itself. Only for steps that write nothing another one reads: a
# step that changes dev/.lake runs by itself.
step_limit() {
  local kb cap max
  if [ -n "${LEANTO_STEPS:-}" ]; then echo "$LEANTO_STEPS"; return; fi
  kb="$(awk '/^MemTotal/ {print $2}' /proc/meminfo)"
  cap="$(cat /sys/fs/cgroup/memory.max 2>/dev/null || true)"
  case "$cap" in ''|*[!0-9]*) ;; *) [ $((cap / 1024)) -ge "$kb" ] || kb=$((cap / 1024)) ;; esac
  max=$((kb / 4000000)); [ "$max" -le "$jobs" ] || max="$jobs"; [ "$max" -ge 1 ] || max=1
  echo "$max"
}
side_by_side() {
  local sbs_max sbs_places sbs_dir sbs_n=0 sbs_i sbs_what sbs_cmd sbs_bad="" sbs_place
  sbs_max="$(step_limit)"; sbs_places="$S/step-places"; mkdir -p "$sbs_places"
  # (not `out`: a caller may export that name to its steps)
  sbs_dir="$(mktemp -d "$S/steps.XXXXXX")"
  while IFS='|' read -r sbs_what sbs_cmd; do
    [ -n "$sbs_cmd" ] || continue
    sbs_n=$((sbs_n + 1)); sbs_what="${sbs_what% }"; echo "$sbs_what" > "$sbs_dir/$sbs_n.what"
    sbs_place=""
    while [ -z "$sbs_place" ]; do
      for sbs_i in $(seq "$sbs_max"); do
        exec 9> "$sbs_places/$sbs_i"
        if flock -n 9; then sbs_place=$sbs_i; break; fi
      done
      [ -n "$sbs_place" ] || sleep 0.2
    done
    ( t=$SECONDS st=0
      bash -c "$sbs_cmd" > "$sbs_dir/$sbs_n.log" 2>&1 < /dev/null || st=$?
      if [ $st = 0 ]; then
        { step "$sbs_what: passed in $((SECONDS - t))s"; cat "$sbs_dir/$sbs_n.log"; } > "$sbs_dir/$sbs_n.out"; cat "$sbs_dir/$sbs_n.out"
      fi
      echo $st > "$sbs_dir/$sbs_n.status" ) &
    exec 9>&-
  done
  wait
  for sbs_i in $(seq "$sbs_n"); do
    [ "$(cat "$sbs_dir/$sbs_i.status" 2>/dev/null)" = 0 ] || sbs_bad="$sbs_bad $sbs_i"
  done
  for sbs_i in $sbs_bad; do step "$(cat "$sbs_dir/$sbs_i.what"): FAILED, exit $(cat "$sbs_dir/$sbs_i.status" 2>/dev/null)"; cat "$sbs_dir/$sbs_i.log"; done
  [ -z "$sbs_bad" ]
}
# does this run include lane $1?
has_lane() { case ",${LEANTO_LANES:-}," in *",$1,"*) return 0 ;; *) return 1 ;; esac; }

snapshots_differ=""
# need_dir/need_file <path> <producer>: a lane that reads build-lane output
# (a core tree in tests/<lang>/gen, a tree under $S/gen, a vector) fails
# here, naming what produces the path, instead of failing later on a
# missing tree (`find: .../gen/javatv: No such file or directory`) or,
# worse, checking an empty tree and passing (rb's find loop over a
# missing tests/rb/gen). The producer is the gen_job/gen_core line in
# tests/lanes/build.sh or tests/lanes/gen.sh (bin/gen core outside lanes).
need_dir() {
  [ -d "$1" ] || { echo "missing directory: $1 (produced by $2)" >&2; return 1; }
}
need_file() {
  [ -f "$1" ] || { echo "missing file: $1 (produced by $2)" >&2; return 1; }
}
check() { # check <actual> <snapshot>: equal, or rewritten with --update
  if $update; then
    rm -rf "$2"; mkdir -p "$(dirname "$2")"; cp -r "$1" "$2"
  elif ! diff -ru "$2" "$1"; then
    snapshots_differ="$snapshots_differ $2"
  fi
}
end_snapshots() {
  if [ -n "$snapshots_differ" ]; then
    echo "snapshots differ (diffs above; bin/test --update rewrites them):$snapshots_differ" >&2; exit 1
  fi
}
