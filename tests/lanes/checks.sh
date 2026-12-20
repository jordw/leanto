# Lane checks: after build, beside the other lanes: leanto check and summary
# of Specs, proposals and Proofs, the runtime models' quotes, the Lean-side
# tests (tests/lean), links, the release gates, gen's writing rules
# (tests/genout) and bin/bump-version --check.
. tests/lanes/lib.sh
step "leanto check Specs proposals Proofs (every spec proved, no sorry, standard axioms)"
if out="$(leanto --root .. check Specs proposals Proofs)"; then echo "$out" | tail -n 1
else echo "$out"; exit 1; fi
leanto --root .. summary Specs proposals Proofs > /dev/null
step "Leanto/Runtime: no sorry or axiom, the quoted runtime source current (tests/runtime-quotes/run.sh)"
bash tests/runtime-quotes/run.sh
step "Lean-side tests (tests/lean: the JSON decoder, workflow runs and replay)"
for f in tests/lean/*.lean; do (cd dev && lake env lean "/work/$f"); done
step "machines: leanto check exit codes and traces (tests/machine/run.sh)"
bash tests/machine/run.sh "$S"
step "machines: Raft leader election, 3 nodes, 2 timeouts (tests/machine/raft.sh)"
bash tests/machine/raft.sh
step "machines: Raft leader-election liveness under per-packet fairness (tests/machine/raftlive.sh)"
bash tests/machine/raftlive.sh
step "machines: Paxos agreement, 3 nodes, 1 proposer, 0 timeouts (tests/machine/paxos.sh)"
bash tests/machine/paxos.sh
step "machines: Paxos agreement, 2 nodes, 2 proposers, 0 timeouts (tests/machine/paxos-two.sh)"
bash tests/machine/paxos-two.sh
step "machines: canonical Raft/Paxos machines against the explorer's own, exhaustively (tests/machine/canon.sh)"
bash tests/machine/canon.sh
step "machines: compiled steps, the interpreter and the fallback print the same (tests/machine/compiled.sh)"
bash tests/machine/compiled.sh
step "machines: liveness under weak fairness, a mutex with and without (tests/machine/live.sh)"
bash tests/machine/live.sh
step "machines: liveness under strong fairness, with and without (tests/machine/strong.sh)"
bash tests/machine/strong.sh
step "machines: liveness at the bound, INCONCLUSIVE (bound) exit 3 vs a real bug exit 1 (tests/machine/bound.sh)"
bash tests/machine/bound.sh
step "machines: symmetry reduction (canon): same verdicts, fewer states, lifted traces (tests/machine/symmetry.sh)"
bash tests/machine/symmetry.sh
step "machines: Paxos reduced by acceptor symmetry; two-proposer mutant fails agreement (tests/machine/paxos-sym.sh)"
bash tests/machine/paxos-sym.sh
step "machines: liveness at the bound, mixed SCC and inconclusive-then-failing (tests/machine/boundmore.sh)"
bash tests/machine/boundmore.sh
step "relative links in tracked markdown (tests/links/check.py)"
python tests/links/check.py
step "the link checker itself, on synthesized anchors (tests/links/test_check.py)"
python tests/links/test_check.py
step "release.yml: workflow_dispatch cannot publish (tests/workflows/check_release_gates.py)"
python tests/workflows/check_release_gates.py
step "gen never overwrites a file it did not write; a refusal changes nothing (tests/genout/run.sh)"
bash tests/genout/run.sh "$S"
step "gen refuses a user's file at a generated subdirectory path (tests/genout/foreign.sh)"
bash tests/genout/foreign.sh "$S"
step "gen --require-spec: constants are exempt (tests/genout/constant.sh)"
bash tests/genout/constant.sh
step "gen --emit-schema: the public interface as JSON, names checked against the generated code (tests/genout/schema.sh)"
bash tests/genout/schema.sh "$S"
step "schema diff: field order and codecs; gen: the cache key and the schema path; api: Map and Except (tests/genout/audit.sh)"
bash tests/genout/audit.sh "$S"
step "models: schema model/dependencies/guarantees/targets (tests/models/schema.sh)"
bash tests/models/schema.sh "$S"
step "models: schema diff (tests/models/diff.sh)"
bash tests/models/diff.sh "$S"
step "models: leanto api (tests/models/api.sh)"
bash tests/models/api.sh "$S"
step "models: the convention, leanto.toml and models check/update (tests/models/convention.sh)"
bash tests/models/convention.sh "$S"
step "bin/bump-version --check (the next patch version: every file that names the version is in PLACES or EXCLUDE)"
v="$(sed -n 's/^version = "\(.*\)"$/\1/p' lakefile.toml)"
base="${v%%-*}"   # a prerelease version's next patch is its base patch + 1
sh bin/bump-version --check "${base%.*}.$((${base##*.} + 1))" > /dev/null
