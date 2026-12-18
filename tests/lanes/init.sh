# Lane init: init.sh and `leanto init` in fresh TypeScript, Ruby, Python, Java
# and Go host projects (in the scratch directory): build, gen, check, run the
# output, idempotence, in two halves side by side. Then --leanto-path
# (tests/init/path.sh): the lakefile's path, relative or warned about.
. tests/lanes/lib.sh
step "leanto init and init.sh (fresh host projects: tests/init/run.sh, its two parts side by side)"
sh tests/init/run.sh "$S/init-a" a > "$S/init-a.log" 2>&1 & a=$!
sh tests/init/run.sh "$S/init-b" b > "$S/init-b.log" 2>&1 & b=$!
st=0; wait $a || st=1; wait $b || st=1
cat "$S/init-a.log" "$S/init-b.log"
[ $st = 0 ]
step "leanto init and init.sh: --leanto-path (tests/init/path.sh)"
sh tests/init/path.sh "$S/init-path"
step "leanto init: agent workflow - skill, proposals, approved contracts (tests/init/workflow.sh)"
sh tests/init/workflow.sh "$S/init-workflow"
step "leanto init: an existing (0.7) host gains the Proposals library (tests/init/existing.sh)"
sh tests/init/existing.sh "$S/init-existing"
step "leanto init: managed Lean bootstrap in fresh hosts and clones (tests/init/bootstrap.sh)"
sh tests/init/bootstrap.sh "$S/init-bootstrap"
step "leanto init: the npm launcher from a packed tarball (tests/init/npm.sh)"
sh tests/init/npm.sh "$S/init-npm"
step "leanto init: first-run acceptance journey (tests/init/first-run.sh)"
sh tests/init/first-run.sh "$S/init-first-run"
step "leanto init: upgrading a previous-release host (tests/init/upgrade.sh)"
sh tests/init/upgrade.sh "$S/init-upgrade"
