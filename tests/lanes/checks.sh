# Lane checks: after build, beside the other lanes: leanto check and summary
# of Specs, proposals and Proofs, the runtime models' quotes, the Lean-side
# tests (tests/lean), links, the release gates
# and bin/bump-version --check. (gen's writing rules and cache are lane
# genout, the models convention lane models, the machine tests lanes machines,
# raft and paxos.)
. tests/lanes/lib.sh
step "leanto check Specs proposals Proofs (every spec proved, no sorry, standard axioms)"
if out="$(leanto --root .. check Specs proposals Proofs)"; then echo "$out" | tail -n 1
else echo "$out"; exit 1; fi
leanto --root .. summary Specs proposals Proofs > /dev/null
step "runtime models (Leanto/Backend/<Language>/): no sorry or axiom, the quoted runtime source current (tests/runtime-quotes/run.sh)"
bash tests/runtime-quotes/run.sh
step "Lean-side tests (tests/lean)"
# (the longest first; SideBySide has a step of its own, with the kernel's check on)
{ for f in tests/lean/FileMutantsTS*.lean $(ls tests/lean/*.lean | grep -v '/FileMutantsTS\|/SideBySide'); do
  echo "$f | cd dev && lake env lean /work/$f"; done; } | side_by_side
step "proofs that the kernel checks side by side, and what a refused one leaves (tests/lean/SideBySide.lean)"
(cd dev && env -u LEANTO_KERNEL lake env lean ../tests/lean/SideBySide.lean)
step "the skill: its Lean is proved and translates, its lemmas exist (tests/skill/run.sh)"
bash tests/skill/run.sh "$S"
step "relative links in tracked markdown (tests/links/check.py)"
python tests/links/check.py
step "the link checker itself, on synthesized anchors (tests/links/test_check.py)"
python tests/links/test_check.py
step "release.yml: workflow_dispatch cannot publish (tests/workflows/check_release_gates.py)"
python tests/workflows/check_release_gates.py
step "bin/bump-version --check (the next patch version: every file that names the version is in PLACES or EXCLUDE)"
v="$(sed -n 's/^version = "\(.*\)"$/\1/p' lakefile.toml)"
base="${v%%-*}"   # a prerelease version's next patch is its base patch + 1
sh bin/bump-version --check "${base%.*}.$((${base##*.} + 1))" > /dev/null
