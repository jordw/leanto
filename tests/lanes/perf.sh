# Lane perf (--full, or bin/test --lang perf): the scaling benchmarks
# (Fixtures/Perf.lean, tests/perf/benches.tsv) timed in Lean and in every
# language on the committed generated code; tests/perf/compare.py compares
# how the times grow (docs/costs.md); then the memory case: a kept map
# version must not grow with later updates (tests/perf/versions.py).
# Results in .lake/perf.
. tests/lanes/lib.sh
for l in ts rb py java go rs; do
  need_dir "tests/$l/gen" "the build lane's gen_core job: gen Fixtures --to $l (tests/lanes/gen.sh)"
done
out=/work/.lake/perf
rm -rf "$out"; mkdir -p "$out"
b=tests/perf/benches.tsv
step "perf: Lean"
(cd dev && lake env lean --run /work/tests/perf/Perf.lean "/work/$b") > "$out/lean.tsv"
step "perf: TypeScript"
node tests/ts/perf.ts "$b" > "$out/ts.tsv"
step "perf: Ruby"
ruby tests/rb/perf.rb "$b" > "$out/rb.tsv"
step "perf: Python"
(cd tests/py && python perf.py "../../$b") > "$out/py.tsv"
step "perf: Java"
javac --release 21 -encoding UTF-8 -d "$S/perf-jout" $(find tests/java/gen -name "*.java" | sort) tests/java/Perf.java tests/java/Versions.java
java -cp "$S/perf-jout" Perf "$b" > "$out/java.tsv"
step "perf: Go"
(cd tests/go && go run ./perf "../../$b") > "$out/go.tsv"
step "perf: Rust"
(cd tests/rs && CARGO_TARGET_DIR=/work/.lake/rs-target cargo run -q --locked --release --bin perf -- "../../$b") > "$out/rs.tsv"
step "perf: growth against Lean (tests/perf/compare.py)"
python tests/perf/compare.py "$out"
step "perf: a kept map version after 400,000 updates (tests/perf/versions.py)"
ruby tests/rb/versions.rb > "$out/versions-rb.tsv"
(cd tests/py && python versions.py) > "$out/versions-py.tsv"
java -cp "$S/perf-jout" Versions > "$out/versions-java.tsv"
(cd tests/go && go run ./versions) > "$out/versions-go.tsv"
python tests/perf/versions.py "$out"
