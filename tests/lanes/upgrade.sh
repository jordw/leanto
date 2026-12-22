# Lane upgrade: a host of the previous release upgraded by this tree's init
# (tests/init/upgrade.sh). It builds that release and this tree in fresh hosts,
# so it has a lane, and a CI job, to itself. What it checks moves only when
# init or the scaffold does: bin/test --verify runs it, a default run does not.
. tests/lanes/lib.sh
if [ "${LEANTO_KERNEL:-}" = skip ]; then step "upgrade: runs under bin/test --verify only"; exit 0; fi
export LEANTO_GEN_CACHE_DIR="$S/gen-cache-upgrade"
step "upgrade: the previous release, built (tests/init/upgrade.sh)"
sh tests/init/upgrade.sh "$S/init-upgrade" tag
side_by_side <<'STEPS'
upgrade: a host pinned to a git tag | sh tests/init/upgrade.sh "$S/init-upgrade" git-pinned
upgrade: a plain rerun | sh tests/init/upgrade.sh "$S/init-upgrade" rerun
upgrade: specs and proofs in libraries named by options | sh tests/init/upgrade.sh "$S/init-upgrade" named-libs
upgrade: specs and proofs in libraries of other names | sh tests/init/upgrade.sh "$S/init-upgrade" own-libs
upgrade: libraries without globs | sh tests/init/upgrade.sh "$S/init-upgrade" no-globs
upgrade: a TypeScript host | sh tests/init/upgrade.sh "$S/init-upgrade" ts
upgrade: a Python host | sh tests/init/upgrade.sh "$S/init-upgrade" py
upgrade: a module name of its own | sh tests/init/upgrade.sh "$S/init-upgrade" own-name
STEPS
