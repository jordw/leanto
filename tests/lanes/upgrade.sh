# Lane upgrade: a host of the previous release upgraded by this tree's init
# (tests/init/upgrade.sh). It builds that release and this tree in fresh hosts,
# so it has a lane, and a CI job, to itself. What it checks moves only when
# init or the scaffold does: bin/test --verify runs it, a default run does not.
. tests/lanes/lib.sh
if [ "${LEANTO_KERNEL:-}" = skip ]; then step "upgrade: runs under bin/test --verify only"; exit 0; fi
export LEANTO_GEN_CACHE_DIR="$S/gen-cache-upgrade"
step "upgrade: a host of the previous release, then this tree's init (tests/init/upgrade.sh)"
sh tests/init/upgrade.sh "$S/init-upgrade"
