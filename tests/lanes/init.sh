# Lane init: init.sh and `leanto init` in fresh TypeScript, Ruby, Python and Go
# host projects (in the scratch directory): build, gen, check, run the
# output, idempotence. Then --leanto-path (tests/init/path.sh): the lakefile's
# path, relative or warned about.
. tests/lanes/lib.sh
step "leanto init and init.sh (fresh host projects: tests/init/run.sh)"
sh tests/init/run.sh "$S/init"
step "leanto init and init.sh: --leanto-path (tests/init/path.sh)"
sh tests/init/path.sh "$S/init-path"
