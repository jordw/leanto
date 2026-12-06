# Lane vectors (every run but --lang build): the conformance vectors
# (tests/vectors/*.lean → tests/vectors/*.json, shared by every language),
# Lean's own runs, must match what is committed. `lean --run` interprets
# them, the slowest first (DeepCodecs alone takes about a minute on 2 cores,
# then Cases, Raft, Semantics), so the lane takes about as long as the slowest.
. tests/lanes/lib.sh
step "vectors (lean --run tests/vectors/*.lean, $jobs at once)"
rm -rf "$S/vectors"; mkdir -p "$S/vectors"
{ for v in DeepCodecs Cases Raft Semantics Codecs; do echo "tests/vectors/$v.lean"; done
  ls tests/vectors/*.lean; } | awk '!seen[$0]++' | xargs -P "$jobs" -I{} sh -c '
  name="$(basename {} .lean | tr "[:upper:]" "[:lower:]")"
  (cd /work/dev && lake env lean --run /work/{}) > "$1/vectors/$name.json" || { echo "lean --run {} failed" >&2; exit 1; }' sh "$S"
# vectors sit next to their Lean generators, so compare file by file
for v in "$S"/vectors/*.json; do check "$v" "tests/vectors/$(basename "$v")"; done
end_snapshots
