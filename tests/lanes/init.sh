# Lane init: init.sh and `leanto init` in fresh TypeScript, Ruby, Python and Go
# host projects (in the scratch directory): build, gen, check, run the
# output, idempotence.
. tests/lanes/lib.sh
step "leanto init and init.sh (fresh host projects: tests/init/run.sh)"
sh tests/init/run.sh "$S/init"
