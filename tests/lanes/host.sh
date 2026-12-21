# Lane host: bounded exhaustive exploration (tests/explore: Paxos and its
# mutants, a host project's model; output against tests/explore/explore.txt)
# and the assumption kit (leanto-kit); tests/host, a host Lean project
# requiring leanto by path (build, generate TS and Ruby into tests/host/gen,
# run them); tests/machine/hardening: the standalone binary refuses a
# lean-toolchain naming another toolchain, and never writes or removes
# outside --out. (One lane: all of them build in tests/host.)
. tests/lanes/lib.sh
step "explore (bounded exhaustive exploration: tests/explore/run.sh)"
sh tests/explore/run.sh > "$S/explore.txt"
check "$S/explore.txt" tests/explore/explore.txt
step "assumption kit (leanto-kit: tests/explore/kit.sh)"
sh tests/explore/kit.sh > "$S/kit.txt"
check "$S/kit.txt" tests/explore/kit.txt
end_snapshots
step "host project (leanto as a Lake dependency: tests/host/run.sh)"
sh tests/host/run.sh
step "the gen cache (tests/host/gencache.sh)"
sh tests/host/gencache.sh
step "hardening (lean-toolchain, --out, module arguments: tests/machine/hardening/run.sh)"
sh tests/machine/hardening/run.sh
