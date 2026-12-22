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
S="${LEANTO_SCRATCH:?run lanes through bin/test}"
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
