# Lane host: tests/host, a host Lean project requiring leanto by path
# (build, generate TS and Ruby into tests/host/gen, run them);
# tests/machine/hardening: the standalone binary refuses a lean-toolchain
# naming another toolchain, and never writes or removes outside --out. (One
# lane: all of them build in tests/host, one after another.)
. tests/lanes/lib.sh
step "host project (leanto as a Lake dependency: tests/host/run.sh)"
sh tests/host/run.sh
step "the gen cache (tests/host/gencache.sh)"
sh tests/host/gencache.sh
step "a leanto of other sources than the project's is refused (tests/host/other-build.sh)"
bash tests/host/other-build.sh
step "hardening (lean-toolchain, --out, module arguments: tests/machine/hardening/run.sh)"
sh tests/machine/hardening/run.sh
