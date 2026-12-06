# Lane host: bounded exhaustive exploration (tests/explore: Paxos and its
# mutants, a host project's model; output against tests/explore/explore.txt)
# and the assumption kit (leanto-kit); tests/host, a host Lean project
# requiring leanto by path (build, regenerate TS and Ruby, snapshot
# tests/host/gen, run them); tests/hardening: the standalone binary refuses a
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
if $update; then sh tests/host/run.sh --update; else sh tests/host/run.sh; fi
step "hardening (lean-toolchain, --out, module arguments: tests/hardening/run.sh)"
sh tests/hardening/run.sh
